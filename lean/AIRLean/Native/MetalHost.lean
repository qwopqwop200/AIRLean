import Lean.Data.Json
import Std.Data.DTreeMap.Raw.Lemmas
import Std.Sync.Mutex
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
  mathMode : Option Nat := none
  mathFloatingPointFunctions : Option Nat := none
  optimizationLevel : Option Nat := none
  languageVersion : Option String := none
  preprocessorMacros : List (String × Json) := []
  preserveInvariance : Option Bool := none
  deriving Inhabited

instance : Repr CompileOptionsSpec where
  reprPrec c _ :=
    let macros := c.preprocessorMacros.map fun (k, v) => s!"({repr k}, {repr v.compress})"
    s!"\{ fastMath := {repr c.fastMath}, mathMode := {repr c.mathMode}, mathFloatingPointFunctions := {repr c.mathFloatingPointFunctions}, optimizationLevel := {repr c.optimizationLevel}, languageVersion := {repr c.languageVersion}, preprocessorMacros := [{String.intercalate ", " macros}], preserveInvariance := {repr c.preserveInvariance} }"

instance : BEq CompileOptionsSpec where
  beq a b :=
    a.fastMath == b.fastMath &&
    a.mathMode == b.mathMode &&
    a.mathFloatingPointFunctions == b.mathFloatingPointFunctions &&
    a.optimizationLevel == b.optimizationLevel &&
    a.languageVersion == b.languageVersion &&
    a.preserveInvariance == b.preserveInvariance &&
    a.preprocessorMacros.map (fun (k, v) => (k, v.compress)) ==
      b.preprocessorMacros.map (fun (k, v) => (k, v.compress))

/-- Function constant value bound via `MTLFunctionConstantValues`. -/
inductive FunctionConstantSpec where
  | bool (value : Bool)
  | char (value : Int)
  | uchar (value : Nat)
  | short (value : Int)
  | ushort (value : Nat)
  | int (value : Int)
  | uint (value : Nat)
  | long (value : Int)
  | ulong (value : Nat)
  | float (value : JsonNumber)
  | half (value : JsonNumber)
  | bfloat (value : JsonNumber)
  | specialFloat (ty : String) (value : String)
  | raw (ty : String) (dataB64 : String)
  deriving Repr, BEq, Inhabited

/-- Buffer binding specification for `--replay`. -/
structure ReplayBufferSpec where
  index : Nat
  length : Nat := 0
  allocLength : Option Nat := none
  dataB64 : Option String := none
  file : Option String := none
  beforeB64 : Option String := none
  beforeFile : Option String := none
  blobPath : Option String := none
  blobOffset : Nat := 0
  blobLength : Option Nat := none
  beforeBlobPath : Option String := none
  beforeBlobOffset : Nat := 0
  beforeBlobLength : Option Nat := none
  offset : Nat := 0
  dumpPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Inline `setBytes` argument binding for `--replay`. -/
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
  targetKind : Option String := none
  targetId : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bindless `useResource:usage:` buffer specification for `--replay` and `--serve`. -/
structure ReplayResourceSpec where
  id : Nat
  length : Nat := 0
  allocLength : Option Nat := none
  offset : Nat := 0
  dataB64 : Option String := none
  file : Option String := none
  beforeB64 : Option String := none
  beforeFile : Option String := none
  blobPath : Option String := none
  blobOffset : Nat := 0
  blobLength : Option Nat := none
  beforeBlobPath : Option String := none
  beforeBlobOffset : Nat := 0
  beforeBlobLength : Option Nat := none
  usage : Nat := 3
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Texture specification (bound or bindless via `useResource:`) for `--replay` and `--serve`. -/
structure ReplayTextureSpec where
  id : Nat
  index : Option Nat := none
  textureType : Nat := 2
  pixelFormat : Nat := 70
  width : Nat := 16
  height : Nat := 16
  depth : Nat := 1
  mipmapLevels : Nat := 1
  arrayLength : Nat := 1
  usage : Nat := 3
  resourceUsage : Nat := 5
  bufferId : Option Nat := none
  bufferKind : Option String := none
  dataB64 : Option String := none
  file : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bindless texture `gpuResourceID._impl` fixup patched into a buffer, bytes, or resource holder. -/
structure ReplayTextureFixupSpec where
  holderKind : String := "buffer"
  index : Nat
  offset : Nat
  targetId : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Full JSON dispatch replay specification consumed by `airlean-metal-host --replay` / `--serve`. -/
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
  resources : List ReplayResourceSpec := []
  textures : List ReplayTextureSpec := []
  textureFixups : List ReplayTextureFixupSpec := []
  threadgroupMemory : List (Nat × Nat) := []
  functionConstants : List (Nat × FunctionConstantSpec) := []
  repeats : Nat := 1
  nondetRepeats : Nat := 1
  shaderValidation : Bool := false
  render : Option Json := none
  deriving Inhabited

instance : Repr ReplaySpec where
  reprPrec s _ :=
    let renderStr := match s.render with | some j => s!"some ({repr j.compress})" | none => "none"
    s!"\{ metallib := {repr s.metallib}, source := {repr s.source}, compileOptions := {repr s.compileOptions}, kernel := {repr s.kernel}, dispatchKind := {repr s.dispatchKind}, grid := {repr s.grid}, threadgroup := {repr s.threadgroup}, buffers := {repr s.buffers}, bytesArgs := {repr s.bytesArgs}, pointerFixups := {repr s.pointerFixups}, resources := {repr s.resources}, textures := {repr s.textures}, textureFixups := {repr s.textureFixups}, threadgroupMemory := {repr s.threadgroupMemory}, functionConstants := {repr s.functionConstants}, repeats := {repr s.repeats}, nondetRepeats := {repr s.nondetRepeats}, shaderValidation := {repr s.shaderValidation}, render := {renderStr} }"

instance : BEq ReplaySpec where
  beq a b :=
    a.metallib == b.metallib &&
    a.source == b.source &&
    a.compileOptions == b.compileOptions &&
    a.kernel == b.kernel &&
    a.dispatchKind == b.dispatchKind &&
    a.grid == b.grid &&
    a.threadgroup == b.threadgroup &&
    a.buffers == b.buffers &&
    a.bytesArgs == b.bytesArgs &&
    a.pointerFixups == b.pointerFixups &&
    a.resources == b.resources &&
    a.textures == b.textures &&
    a.textureFixups == b.textureFixups &&
    a.threadgroupMemory == b.threadgroupMemory &&
    a.functionConstants == b.functionConstants &&
    a.repeats == b.repeats &&
    a.nondetRepeats == b.nondetRepeats &&
    a.shaderValidation == b.shaderValidation &&
    a.render.map Json.compress == b.render.map Json.compress

/-- Output buffer digest and optional dump path returned by `--replay`. -/
structure ReplayOutput where
  index : Nat
  length : Nat
  sha256 : String
  dumpPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Structured result returned by `airlean-metal-host --replay` / `--serve`. -/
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
  repeatOutputs : List (List ReplayOutput) := []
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

private def supportedFcTypes : List String := [
  "bool", "char", "uchar", "short", "ushort", "int", "uint", "long", "ulong", "float", "half", "bfloat",
  "bool2", "bool3", "bool4",
  "char2", "char3", "char4",
  "uchar2", "uchar3", "uchar4",
  "short2", "short3", "short4",
  "ushort2", "ushort3", "ushort4",
  "int2", "int3", "int4",
  "uint2", "uint3", "uint4",
  "long2", "long3", "long4",
  "ulong2", "ulong3", "ulong4",
  "half2", "half3", "half4",
  "bfloat2", "bfloat3", "bfloat4",
  "float2", "float3", "float4"
]

private def isSpecialFloatToken (s : String) : Bool :=
  let t := s.trimAscii.toString.toLower
  ["nan", "+nan", "-nan", "inf", "+inf", "infinity", "+infinity", "-inf", "-infinity"].contains t

/-- Strict C/MSL preprocessor macro identifier check: `[A-Za-z_][A-Za-z0-9_]*` (no leading digit). -/
def isValidMacroName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c0 :: rest =>
    let isStart := ('A' ≤ c0 && c0 ≤ 'Z') || ('a' ≤ c0 && c0 ≤ 'z') || c0 == '_'
    let isCont (c : Char) := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_'
    isStart && rest.all isCont

/-- Reject control characters (including CR, LF, NUL, DEL) in preprocessor macro string values. -/
def isValidMacroValStr (s : String) : Bool :=
  s.toList.all fun c => 32 ≤ c.toNat && c.toNat != 127

private def parseStrictDigits? (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all (fun c => '0' ≤ c && c ≤ '9') then none
  else match s.toList with
    | '0' :: _ :: _ => none
    | _ => s.toNat?

/-- Normalize a Metal language version string (`"2.4"`, `"3.1"`, `"metal3.1"`, `"macos-metal2.4"`)
    to `"macos-metalX.Y"` for Metal 1.x/2.x and `"metalX.Y"` for Metal 3.x+ when valid (`1 ≤ maj ≤ 10`, `min ≤ 20`).
    Rejects leading zeros (e.g. `"02.04"`), `"ios-metal*"`, and invalid formats. -/
def normalizeLanguageVersion? (raw : String) : Option String :=
  let s0 := raw.trimAscii.toString.toLower
  if s0.startsWith "ios-metal" then none
  else
    let s :=
      if s0.startsWith "macos-metal" then (s0.drop 11).toString
      else if s0.startsWith "metal" then (s0.drop 5).toString
      else s0
    match s.splitOn "." with
    | [majS, minS] =>
      match parseStrictDigits? majS, parseStrictDigits? minS with
      | some maj, some min =>
        if 1 ≤ maj && maj ≤ 10 && min ≤ 20 then
          some (if maj < 3 then s!"macos-metal{maj}.{min}" else s!"metal{maj}.{min}")
        else none
      | _, _ => none
    | _ => none

/-- Convert a numeric `MTLLanguageVersion` (`(maj <<< 16) ||| min`, e.g. `0x30001` = `196609`)
    to `"macos-metalX.Y"` for Metal 1.x/2.x and `"metalX.Y"` for Metal 3.x+ when valid (`1 ≤ maj ≤ 10`, `min ≤ 20`). -/
def languageVersionOfNat? (n : Nat) : Option String :=
  let maj := n >>> 16
  let min := n &&& 0xffff
  if 1 ≤ maj && maj ≤ 10 && min ≤ 20 then
    some (if maj < 3 then s!"macos-metal{maj}.{min}" else s!"metal{maj}.{min}")
  else none

private def isValidMacroVal : Json → Bool
  | .str s => isValidMacroValStr s
  | .bool _ | .num _ => true
  | _ => false

private def jBoolPair? (j : Json) (snake camel : String) : Except String (Option Bool) :=
  match jGet? j snake, jGet? j camel with
  | some (.bool a), some (.bool b) =>
    if a == b then .ok (some a)
    else .error s!"CompileOptionsSpec: conflicting {snake} and {camel}"
  | some (.bool a), none | some (.bool a), some .null => .ok (some a)
  | none, some (.bool b) | some .null, some (.bool b) => .ok (some b)
  | none, none | some .null, none | none, some .null | some .null, some .null => .ok none
  | some _, _ => .error s!"CompileOptionsSpec: {snake} must be a boolean"
  | _, some _ => .error s!"CompileOptionsSpec: {camel} must be a boolean"

private def parseLangVersionFromObj (j : Json) : Except String (Option String) := do
  let strOpt (k : String) : Except String (Option String) :=
    match jGet? j k with
    | none | some .null => .ok none
    | some (.str s) =>
      if s.trimAscii.toString.isEmpty then .ok none
      else match normalizeLanguageVersion? s with
        | some norm => .ok (some norm)
        | none => .error s!"CompileOptionsSpec: invalid {k} '{s}'"
    | some _ => .error s!"CompileOptionsSpec: {k} must be a string"
  let lvSnake ← strOpt "language_version"
  let lvCamelStr ← strOpt "languageVersionStr"
  let lvCamel ← match jGet? j "languageVersion" with
    | none | some .null => .ok none
    | some (.str s) =>
      if s.trimAscii.toString.isEmpty then .ok none
      else match normalizeLanguageVersion? s with
        | some norm => .ok (some norm)
        | none => .error s!"CompileOptionsSpec: invalid languageVersion '{s}'"
    | some (.num n) =>
      match asNat? (.num n) with
      | some v =>
        match languageVersionOfNat? v with
        | some norm => .ok (some norm)
        | none => .error s!"CompileOptionsSpec: invalid numeric languageVersion {v}"
      | none => .error "CompileOptionsSpec: languageVersion must be non-negative integer"
    | some _ => .error "CompileOptionsSpec: languageVersion must be a string or integer"
  let vals := [lvSnake, lvCamelStr, lvCamel].filterMap id
  match vals.eraseDups with
  | [] => .ok none
  | [v] => .ok (some v)
  | _ => .error "CompileOptionsSpec: conflicting language version fields"

private def parseMathModeField? (j : Json) : Except String (Option Nat) :=
  let parseOne (label : String) (v : Json) : Except String Nat :=
    match asNat? v with
    | some n => if n ≤ 2 then .ok n else .error s!"CompileOptionsSpec: invalid {label} {n}"
    | none =>
      match asStr? v with
      | some s =>
        match s.trimAscii.toString.toLower with
        | "safe" => .ok 0
        | "relaxed" => .ok 1
        | "fast" => .ok 2
        | _ => .error s!"CompileOptionsSpec: invalid {label} '{s}'"
      | none => .error s!"CompileOptionsSpec: {label} must be an integer or string"
  match jGet? j "mathMode", jGet? j "math_mode" with
  | none, none | some .null, none | none, some .null | some .null, some .null => .ok none
  | some v1, none | some v1, some .null => some <$> parseOne "mathMode" v1
  | none, some v2 | some .null, some v2 => some <$> parseOne "math_mode" v2
  | some v1, some v2 => do
    let a ← parseOne "mathMode" v1
    let b ← parseOne "math_mode" v2
    if a == b then .ok (some a) else .error "CompileOptionsSpec: conflicting mathMode and math_mode"

private def parseMathFpFuncsField? (j : Json) : Except String (Option Nat) :=
  let parseOne (v : Json) : Except String Nat :=
    match asNat? v with
    | some n => if n ≤ 1 then .ok n else .error s!"CompileOptionsSpec: invalid mathFloatingPointFunctions {n}"
    | none =>
      match asStr? v with
      | some s =>
        match s.trimAscii.toString.toLower with
        | "fast" => .ok 0
        | "precise" => .ok 1
        | _ => .error s!"CompileOptionsSpec: invalid mathFloatingPointFunctions '{s}'"
      | none => .error "CompileOptionsSpec: mathFloatingPointFunctions must be an integer or string"
  match jGet? j "mathFloatingPointFunctions", jGet? j "math_floating_point_functions" with
  | none, none | some .null, none | none, some .null | some .null, some .null => .ok none
  | some v1, none | some v1, some .null => some <$> parseOne v1
  | none, some v2 | some .null, some v2 => some <$> parseOne v2
  | some v1, some v2 => do
    let a ← parseOne v1; let b ← parseOne v2
    if a == b then .ok (some a) else .error "CompileOptionsSpec: conflicting mathFloatingPointFunctions fields"

private def parseOptLevelField? (j : Json) : Except String (Option Nat) :=
  let parseOne (v : Json) : Except String Nat :=
    match asNat? v with
    | some n => if n ≤ 1 then .ok n else .error s!"CompileOptionsSpec: invalid optimizationLevel {n}"
    | none =>
      match asStr? v with
      | some s =>
        match s.trimAscii.toString.toLower with
        | "default" => .ok 0
        | "size" => .ok 1
        | _ => .error s!"CompileOptionsSpec: invalid optimizationLevel '{s}'"
      | none => .error "CompileOptionsSpec: optimizationLevel must be an integer or string"
  match jGet? j "optimizationLevel", jGet? j "optimization_level" with
  | none, none | some .null, none | none, some .null | some .null, some .null => .ok none
  | some v1, none | some v1, some .null => some <$> parseOne v1
  | none, some v2 | some .null, some v2 => some <$> parseOne v2
  | some v1, some v2 => do
    let a ← parseOne v1; let b ← parseOne v2
    if a == b then .ok (some a) else .error "CompileOptionsSpec: conflicting optimizationLevel fields"

def CompileOptionsSpec.toJson (c : CompileOptionsSpec) : Json :=
  Json.mkObj ([("fast_math", jOptBool c.fastMath), ("language_version", jOptStr c.languageVersion)] ++
    jOptField "mathMode" (fun n => Json.num n) c.mathMode ++
    jOptField "mathFloatingPointFunctions" (fun n => Json.num n) c.mathFloatingPointFunctions ++
    jOptField "optimizationLevel" (fun n => Json.num n) c.optimizationLevel ++
    jOptField "preserve_invariance" .bool c.preserveInvariance ++
    (if c.preprocessorMacros.isEmpty then [] else [("preprocessor_macros", Json.mkObj c.preprocessorMacros)]))

def CompileOptionsSpec.fromJson : Json → Except String CompileOptionsSpec
  | j@(.obj _) => do
    let parseOptBool (k : String) : Except String (Option Bool) :=
      match jGet? j k with
      | none | some .null => .ok none
      | some (.bool b) => .ok (some b)
      | some _ => .error s!"CompileOptionsSpec: {k} must be a boolean"
    let fmSnake ← parseOptBool "fast_math"
    let fmCamel ← parseOptBool "fastMathEnabled"
    let fmBase ← match fmSnake, fmCamel with
      | some a, some b =>
        if a == b then .ok (some a)
        else throw "CompileOptionsSpec: conflicting fast_math and fastMathEnabled"
      | some a, none => .ok (some a)
      | none, some b => .ok (some b)
      | none, none => .ok none
    let mathFast ← parseOptBool "mathFast"
    let mathSafe ← parseOptBool "mathSafe"
    if mathFast == some true && mathSafe == some true then
      throw "CompileOptionsSpec: conflicting mathFast and mathSafe"
    let mathMode ← parseMathModeField? j
    let mathFloatingPointFunctions ← parseMathFpFuncsField? j
    let optimizationLevel ← parseOptLevelField? j
    -- On macOS 15+, interpose.m records explicit mathMode: 0 (safe) alongside deprecated
    -- fastMathEnabled: true. Only allow that specific override; reject explicit conflicts.
    let fastMath ← match mathMode with
      | some 0 =>
        if fmSnake == some true then
          throw "CompileOptionsSpec: conflicting mathMode=0 and fast_math=true"
        if mathFast == some true then
          throw "CompileOptionsSpec: conflicting mathMode=0 and mathFast=true"
        pure (some false)
      | some 2 =>
        if fmSnake == some false then
          throw "CompileOptionsSpec: conflicting mathMode=2 and fast_math=false"
        if fmCamel == some false then
          throw "CompileOptionsSpec: conflicting mathMode=2 and fastMathEnabled=false"
        if mathSafe == some true then
          throw "CompileOptionsSpec: conflicting mathMode=2 and mathSafe=true"
        pure (some true)
      | some _ =>
        if fmSnake.isSome then
          throw "CompileOptionsSpec: conflicting relaxed mathMode and fast_math"
        if mathFast == some true || mathSafe == some true then
          throw "CompileOptionsSpec: conflicting relaxed mathMode and mathFast/mathSafe"
        pure none
      | none =>
        match fmBase with
        | some true =>
          if mathSafe == some true then
            throw "CompileOptionsSpec: conflicting fast_math=true and mathSafe=true"
          pure (some true)
        | some false =>
          if mathFast == some true then
            throw "CompileOptionsSpec: conflicting fast_math=false and mathFast=true"
          pure (some false)
        | none =>
          if mathFast == some true then pure (some true)
          else if mathSafe == some true then pure (some false)
          else pure none
    let languageVersion ← parseLangVersionFromObj j
    let preserveInvariance ← jBoolPair? j "preserve_invariance" "preserveInvariance"
    let parseMacros (k : String) : Except String (Option (List (String × Json))) :=
      match jGet? j k with
      | none | some .null => .ok none
      | some (.obj kv) => do
        let parsed ← kv.toList.mapM fun (mKey, mVal) => do
          if !isValidMacroName mKey then
            throw s!"CompileOptionsSpec: invalid preprocessor macro name '{mKey}'"
          if !isValidMacroVal mVal then
            throw s!"CompileOptionsSpec: invalid preprocessor macro value for '{mKey}'"
          pure (mKey, mVal)
        pure (some parsed)
      | some _ => .error s!"CompileOptionsSpec: {k} must be an object"
    let mSnake ← parseMacros "preprocessor_macros"
    let mCamel ← parseMacros "preprocessorMacros"
    let macrosEq (a b : List (String × Json)) : Bool :=
      a.length == b.length && a.all fun (k, v) =>
        match b.lookup k with
        | some v' => v.compress == v'.compress
        | none => false
    let macros ← match mSnake, mCamel with
      | none, none => pure []
      | some a, none => pure a
      | none, some b => pure b
      | some a, some b =>
        if macrosEq a b then pure a
        else throw "CompileOptionsSpec: conflicting preprocessor_macros and preprocessorMacros"
    .ok { fastMath, mathMode, mathFloatingPointFunctions, optimizationLevel, languageVersion,
          preprocessorMacros := macros, preserveInvariance }
  | _ => .error "CompileOptionsSpec: expected JSON object"

private def parseSignedRange (ty : String) (v : Json) (lo hi : Int) (ctor : Int → FunctionConstantSpec) :
    Except String FunctionConstantSpec :=
  match asInt? v with
  | some i =>
    if lo ≤ i && i ≤ hi then .ok (ctor i)
    else .error s!"FunctionConstantSpec: value {i} out of range for {ty}"
  | none => .error s!"FunctionConstantSpec: expected integer for {ty}, got {v.compress}"

private def parseUnsignedRange (ty : String) (v : Json) (hi : Nat) (ctor : Nat → FunctionConstantSpec) :
    Except String FunctionConstantSpec :=
  match asNat? v with
  | some n =>
    if n ≤ hi then .ok (ctor n)
    else .error s!"FunctionConstantSpec: value {n} out of range for {ty}"
  | none => .error s!"FunctionConstantSpec: expected unsigned integer for {ty}, got {v.compress}"

private def parseFloatFc (ty : String) (v : Json) (ctor : JsonNumber → FunctionConstantSpec) :
    Except String FunctionConstantSpec :=
  match v with
  | .num f => .ok (ctor f)
  | .str s =>
    if isSpecialFloatToken s then .ok (.specialFloat ty s.trimAscii.toString.toLower)
    else .error s!"FunctionConstantSpec: invalid {ty} string value '{s}'"
  | _ => .error s!"FunctionConstantSpec: expected numeric or special-float {ty} value"

def FunctionConstantSpec.toJson : FunctionConstantSpec → Json
  | .bool b => Json.mkObj [("type", .str "bool"), ("value", .bool b)]
  | .char i => Json.mkObj [("type", .str "char"), ("value", .num (JsonNumber.fromInt i))]
  | .uchar n => Json.mkObj [("type", .str "uchar"), ("value", .num n)]
  | .short i => Json.mkObj [("type", .str "short"), ("value", .num (JsonNumber.fromInt i))]
  | .ushort n => Json.mkObj [("type", .str "ushort"), ("value", .num n)]
  | .int i => Json.mkObj [("type", .str "int"), ("value", .num (JsonNumber.fromInt i))]
  | .uint n => Json.mkObj [("type", .str "uint"), ("value", .num n)]
  | .long i => Json.mkObj [("type", .str "long"), ("value", .num (JsonNumber.fromInt i))]
  | .ulong n => Json.mkObj [("type", .str "ulong"), ("value", .num n)]
  | .float f => Json.mkObj [("type", .str "float"), ("value", .num f)]
  | .half f => Json.mkObj [("type", .str "half"), ("value", .num f)]
  | .bfloat f => Json.mkObj [("type", .str "bfloat"), ("value", .num f)]
  | .specialFloat ty s => Json.mkObj [("type", .str ty), ("value", .str s)]
  | .raw ty b64 => Json.mkObj [("type", .str ty), ("raw", .str b64)]

def FunctionConstantSpec.fromJson (j : Json) : Except String FunctionConstantSpec := do
  let ty := (← reqStr j "type").trimAscii.toString.toLower
  if !supportedFcTypes.contains ty then
    throw s!"FunctionConstantSpec: unsupported type '{ty}'"
  match jGet? j "raw" with
  | some .null | none =>
    let v ← reqField j "value"
    match ty with
    | "bool" => (asBool? v).elim (.error "FunctionConstantSpec: expected bool value") (.ok ∘ .bool)
    | "char" => parseSignedRange "char" v (-128) 127 .char
    | "uchar" => parseUnsignedRange "uchar" v 255 .uchar
    | "short" => parseSignedRange "short" v (-32768) 32767 .short
    | "ushort" => parseUnsignedRange "ushort" v 65535 .ushort
    | "int" => parseSignedRange "int" v (-2147483648) 2147483647 .int
    | "uint" => parseUnsignedRange "uint" v 4294967295 .uint
    | "long" => parseSignedRange "long" v (-9223372036854775808) 9223372036854775807 .long
    | "ulong" => parseUnsignedRange "ulong" v 18446744073709551615 .ulong
    | "float" => parseFloatFc "float" v .float
    | "half" => parseFloatFc "half" v .half
    | "bfloat" => parseFloatFc "bfloat" v .bfloat
    | other => .error s!"FunctionConstantSpec: vector type '{other}' requires 'raw' base64"
  | some (.str b64) =>
    if b64.isEmpty then .error "FunctionConstantSpec: 'raw' must be non-empty base64"
    else .ok (.raw ty b64)
  | some _ => .error "FunctionConstantSpec: 'raw' must be a string"

def ReplayBufferSpec.toJson (b : ReplayBufferSpec) : Json :=
  Json.mkObj ([
    ("index", .num b.index), ("length", .num b.length), ("data_b64", jOptStr b.dataB64),
    ("file", jOptStr b.file), ("offset", .num b.offset), ("dump_path", jOptStr b.dumpPath)
  ] ++ jOptField "alloc_length" (fun n => Json.num n) b.allocLength
    ++ jOptField "before_b64" Json.str b.beforeB64
    ++ jOptField "before_file" Json.str b.beforeFile
    ++ jOptField "blob_path" Json.str b.blobPath
    ++ (if b.blobPath.isSome || b.blobOffset != 0 then [("blob_offset", .num b.blobOffset)] else [])
    ++ jOptField "blob_length" (fun n => Json.num n) b.blobLength
    ++ jOptField "before_blob_path" Json.str b.beforeBlobPath
    ++ (if b.beforeBlobPath.isSome || b.beforeBlobOffset != 0 then [("before_blob_offset", .num b.beforeBlobOffset)] else [])
    ++ jOptField "before_blob_length" (fun n => Json.num n) b.beforeBlobLength)

def ReplayBufferSpec.fromJson (j : Json) : Except String ReplayBufferSpec := do
  let index ← reqNat j "index"
  .ok {
    index, length := jNat j "length" 0, allocLength := jNat? j "alloc_length",
    offset := jNat j "offset" 0,
    dataB64 := jStrNE? j "data_b64", file := jStrNE? j "file",
    beforeB64 := jStrNE? j "before_b64", beforeFile := jStrNE? j "before_file",
    blobPath := jStrNE? j "blob_path",
    blobOffset := jNat j "blob_offset" 0,
    blobLength := jNat? j "blob_length",
    beforeBlobPath := jStrNE? j "before_blob_path",
    beforeBlobOffset := jNat j "before_blob_offset" 0,
    beforeBlobLength := jNat? j "before_blob_length",
    dumpPath := jStrNE? j "dump_path"
  }

def ReplayBytesSpec.toJson (b : ReplayBytesSpec) : Json :=
  Json.mkObj [("index", .num b.index), ("data_b64", .str b.dataB64)]

def ReplayBytesSpec.fromJson (j : Json) : Except String ReplayBytesSpec := do
  let index ← reqNat j "index"
  let dataB64 ← reqStr j "data_b64"
  .ok { index, dataB64 }

def ReplayFixupSpec.toJson (f : ReplayFixupSpec) : Json :=
  Json.mkObj ([
    ("holder_kind", .str f.holderKind), ("index", .num f.index),
    ("offset", .num f.offset), ("target_index", .num f.targetIndex),
    ("target_offset", .num f.targetOffset)
  ] ++ jOptField "target_kind" Json.str f.targetKind
    ++ jOptField "target_id" (fun n => Json.num n) f.targetId)

def ReplayFixupSpec.fromJson (j : Json) : Except String ReplayFixupSpec := do
  let targetId := jNat? j "target_id"
  let targetIndex ← match jNat? j "target_index" with
    | some ti => pure ti
    | none =>
      match targetId with
      | some tid => pure tid
      | none => .error "ReplayFixupSpec: missing 'target_index' or 'target_id'"
  .ok {
    holderKind := jStr j "holder_kind" "buffer",
    index := ← reqNat j "index",
    offset := ← reqNat j "offset",
    targetIndex,
    targetOffset := jNat j "target_offset" 0,
    targetKind := jStrNE? j "target_kind",
    targetId
  }

def ReplayResourceSpec.toJson (r : ReplayResourceSpec) : Json :=
  Json.mkObj ([
    ("id", .num r.id), ("length", .num r.length), ("offset", .num r.offset),
    ("usage", .num r.usage)
  ] ++ jOptField "alloc_length" (fun n => Json.num n) r.allocLength
    ++ jOptField "data_b64" Json.str r.dataB64
    ++ jOptField "file" Json.str r.file
    ++ jOptField "before_b64" Json.str r.beforeB64
    ++ jOptField "before_file" Json.str r.beforeFile
    ++ jOptField "blob_path" Json.str r.blobPath
    ++ (if r.blobPath.isSome || r.blobOffset != 0 then [("blob_offset", .num r.blobOffset)] else [])
    ++ jOptField "blob_length" (fun n => Json.num n) r.blobLength
    ++ jOptField "before_blob_path" Json.str r.beforeBlobPath
    ++ (if r.beforeBlobPath.isSome || r.beforeBlobOffset != 0 then [("before_blob_offset", .num r.beforeBlobOffset)] else [])
    ++ jOptField "before_blob_length" (fun n => Json.num n) r.beforeBlobLength)

def ReplayResourceSpec.fromJson (j : Json) : Except String ReplayResourceSpec := do
  let id ← match jNat? j "id" with
    | some n => pure n
    | none => reqNat j "index"
  .ok {
    id,
    length := jNat j "length" 0,
    allocLength := jNat? j "alloc_length",
    offset := jNat j "offset" 0,
    dataB64 := jStrNE? j "data_b64",
    file := jStrNE? j "file",
    beforeB64 := jStrNE? j "before_b64",
    beforeFile := jStrNE? j "before_file",
    blobPath := jStrNE? j "blob_path",
    blobOffset := jNat j "blob_offset" 0,
    blobLength := jNat? j "blob_length",
    beforeBlobPath := jStrNE? j "before_blob_path",
    beforeBlobOffset := jNat j "before_blob_offset" 0,
    beforeBlobLength := jNat? j "before_blob_length",
    usage := jNat j "usage" 3
  }

def ReplayTextureSpec.toJson (t : ReplayTextureSpec) : Json :=
  Json.mkObj ([
    ("id", .num t.id),
    ("type", .num t.textureType),
    ("pixel_format", .num t.pixelFormat),
    ("width", .num t.width),
    ("height", .num t.height),
    ("depth", .num t.depth),
    ("mipmap_levels", .num t.mipmapLevels),
    ("array_length", .num t.arrayLength),
    ("usage", .num t.usage),
    ("resource_usage", .num t.resourceUsage)
  ] ++ jOptField "index" (fun n => Json.num n) t.index
    ++ jOptField "buffer_id" (fun n => Json.num n) t.bufferId
    ++ jOptField "buffer_kind" Json.str t.bufferKind
    ++ jOptField "data_b64" Json.str t.dataB64
    ++ jOptField "file" Json.str t.file)

def ReplayTextureSpec.fromJson (j : Json) : Except String ReplayTextureSpec := do
  let index := jNat? j "index"
  let id ← match jNat? j "id" with
    | some n => pure n
    | none => match index with | some idx => pure idx | none => .error "ReplayTextureSpec: missing 'id' or 'index'"
  .ok {
    id, index,
    textureType := jNat j "type" (jNat j "texture_type" 2),
    pixelFormat := jNat j "pixel_format" 70,
    width := jNat j "width" 16,
    height := jNat j "height" 16,
    depth := jNat j "depth" 1,
    mipmapLevels := jNat j "mipmap_levels" 1,
    arrayLength := jNat j "array_length" 1,
    usage := jNat j "usage" 3,
    resourceUsage := jNat j "resource_usage" 5,
    bufferId := jNat? j "buffer_id",
    bufferKind := jStrNE? j "buffer_kind",
    dataB64 := jStrNE? j "data_b64",
    file := jStrNE? j "file"
  }

def ReplayTextureFixupSpec.toJson (f : ReplayTextureFixupSpec) : Json :=
  Json.mkObj [
    ("holder_kind", .str f.holderKind),
    ("index", .num f.index),
    ("offset", .num f.offset),
    ("target_id", .num f.targetId)
  ]

def ReplayTextureFixupSpec.fromJson (j : Json) : Except String ReplayTextureFixupSpec := do
  let targetId ← match jNat? j "target_id" with
    | some n => pure n
    | none => match jNat? j "texture_id" with
      | some n => pure n
      | none => reqNat j "target_index"
  .ok {
    holderKind := jStr j "holder_kind" "buffer",
    index := ← reqNat j "index",
    offset := ← reqNat j "offset",
    targetId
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
  let base := Json.mkObj ([("metallib", jOptStr s.metallib), ("source", jOptStr s.source)] ++
    commonDispatchFields s.compileOptions s.dispatchKind s.grid s.threadgroup s.buffers s.bytesArgs ++ [
    ("pointer_fixups", jArrMap ReplayFixupSpec.toJson s.pointerFixups),
    ("resources", jArrMap ReplayResourceSpec.toJson s.resources),
    ("textures", jArrMap ReplayTextureSpec.toJson s.textures),
    ("texture_fixups", jArrMap ReplayTextureFixupSpec.toJson s.textureFixups),
    ("threadgroup_memory", Json.mkObj (s.threadgroupMemory.map fun (k, v) => (toString k, .num v))),
    ("function_constants", Json.mkObj (s.functionConstants.map fun (k, fc) => (toString k, fc.toJson))),
    ("repeats", .num s.repeats), ("nondet_repeats", .num s.nondetRepeats),
    ("shader_validation", .bool s.shaderValidation),
    ("render", s.render.getD .null)
  ])
  base.setObjVal! "kernel" (.str s.kernel)

def ReplaySpec.fromJson (j : Json) : Except String ReplaySpec := do
  let render := match jGet? j "render" with
    | none | some .null => none
    | some v => some v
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
    resources := ← parseArrField "ReplaySpec" "resources" ReplayResourceSpec.fromJson j,
    textures := ← parseArrField "ReplaySpec" "textures" ReplayTextureSpec.fromJson j,
    textureFixups := ← parseArrField "ReplaySpec" "texture_fixups" ReplayTextureFixupSpec.fromJson j,
    threadgroupMemory := ← parseNatMapField "ReplaySpec" "threadgroup_memory" "numeric" asNatE j,
    functionConstants := ← parseNatMapField "ReplaySpec" "function_constants" "function constant" FunctionConstantSpec.fromJson j,
    repeats := jNat j "repeats" 1,
    nondetRepeats := jNat j "nondet_repeats" 1,
    shaderValidation := jBool j "shader_validation" false,
    render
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

private def parseRepeatOutputsField (j : Json) : Except String (List (List ReplayOutput)) :=
  match jFirst? j ["repeat_outputs"] with
  | none => pure []
  | some (.arr arr) =>
    arr.toList.mapM fun item =>
      match item with
      | .arr inner => inner.toList.mapM ReplayOutput.fromJson
      | _ => .error "ReplayResult.repeat_outputs entries must be arrays"
  | some _ => .error "ReplayResult.repeat_outputs must be an array"

def ReplayResult.toJson (r : ReplayResult) : Json :=
  Json.mkObj ([
    ("ok", .bool r.ok), ("device", .str r.device), ("gpu_family", .str r.gpuFamily),
    ("kernel", .str r.kernel), ("status", .str r.status), ("error", jOptStr r.error),
    ("shader_validation_stderr", .str r.shaderValidationStderr),
    ("elapsed_ns", .num r.elapsedNs),
    ("max_total_threads_per_threadgroup", .num r.maxTotalThreadsPerThreadgroup),
    ("thread_execution_width", .num r.threadExecutionWidth),
    ("outputs", jArrMap ReplayOutput.toJson r.outputs)
  ] ++ (if r.repeatOutputs.isEmpty then [] else
    [("repeat_outputs", jArrMap (jArrMap ReplayOutput.toJson) r.repeatOutputs)]))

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
    outputs := ← parseArrField "ReplayResult" "outputs" ReplayOutput.fromJson j,
    repeatOutputs := ← parseRepeatOutputsField j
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
  unfold ReplaySpec.toJson
  simp only [Json.setObjVal!, Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?, Std.TreeMap.Raw.insert,
    Std.TreeMap.Raw.ofList, Std.DTreeMap.Raw.Const.ofList]
  have hwf : ∀ (xs : List (String × Json)),
      ({ inner := Std.DTreeMap.Internal.Impl.Const.ofList xs } :
        Std.DTreeMap.Raw String (fun _ => Json) compare).WF :=
    fun _ => ⟨Std.DTreeMap.Internal.Impl.WF.constInsertMany Std.DTreeMap.Internal.Impl.WF.empty⟩
  rw [Std.DTreeMap.Raw.Const.get?_insert_self (hwf _)]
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

/-- Every serialized `MetalDeviceInfo` preserves its `"available"` field verbatim. -/
theorem MetalDeviceInfo.toJson_available (info : MetalDeviceInfo) :
    info.toJson.getObjVal? "available" = .ok (.bool info.available) := rfl

/-! ### `IO.Process` wrappers (strictly outside Lean's TCB) -/

private def isRegularFile (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok md => return md.type == .file
  | .error _ => return false

private def findExistingPath : List System.FilePath → IO (Option System.FilePath)
  | [] => pure none
  | p :: ps => do if ← isRegularFile p then pure (some p) else findExistingPath ps

private def isStopAncestorDir (dir : System.FilePath) : Bool :=
  let s := dir.toString
  let norm := if s.length > 1 && s.endsWith "/" then (s.dropEnd 1).toString else s
  norm == "/" || norm == "/tmp" || norm == "/private/tmp" ||
    norm == "/var/tmp" || norm == "/private/var/tmp" ||
    norm == "/var" || norm == "/Users" || norm == "/private/var"

private def hostCandidatesInDir (dir : System.FilePath) : List System.FilePath :=
  let parentBin := match dir.parent with
    | some parent => if parent == dir || isStopAncestorDir parent then [] else [dir / ".." / "bin" / "airlean-metal-host"]
    | none => []
  [dir / "airlean-metal-host"] ++ parentBin ++ [dir / "out" / "bin" / "airlean-metal-host"]

private def appAncestorHostCandidates : Nat → System.FilePath → List System.FilePath
  | 0, dir => if isStopAncestorDir dir then [] else hostCandidatesInDir dir
  | n + 1, dir =>
    if isStopAncestorDir dir then []
    else
      let here := hostCandidatesInDir dir
      match dir.parent with
      | some parent =>
        if parent == dir || isStopAncestorDir parent then here
        else here ++ appAncestorHostCandidates n parent
      | none => here

/-- Locate the standalone `airlean-metal-host` executable.
Checks `explicit?`, then `AIRLEAN_METAL_HOST`, then `IO.appPath` ancestors (up to 4 levels),
then CWD-relative output locations and `extraCandidates`. -/
def locateMetalHost (explicit? : Option String := none)
    (extraCandidates : List System.FilePath := []) : IO (Option System.FilePath) := do
  match explicit? with
  | some p =>
    let fp : System.FilePath := p
    if ← isRegularFile fp then pure (some fp) else pure none
  | none =>
    let envCandidates : List System.FilePath := match ← IO.getEnv "AIRLEAN_METAL_HOST" with
      | some p => if p.isEmpty then [] else [System.FilePath.mk p]
      | none => []
    let appCandidates : List System.FilePath ← try
        let app ← IO.appPath
        let realApp ← try IO.FS.realPath app catch _ => pure app
        let rawCands := app.parent.toList.flatMap (appAncestorHostCandidates 4)
        let realCands :=
          if realApp == app then []
          else realApp.parent.toList.flatMap (appAncestorHostCandidates 4)
        pure (rawCands ++ realCands)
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

private def knownCompileOptionKeys : List String := [
  "fast_math", "fastMathEnabled",
  "language_version", "languageVersion", "languageVersionStr",
  "preserve_invariance", "preserveInvariance",
  "preprocessor_macros", "preprocessorMacros",
  "mathMode", "math_mode", "mathFast", "mathSafe",
  "mathFloatingPointFunctions", "math_floating_point_functions",
  "optimizationLevel", "optimization_level",
  "libraryType", "enableLogging", "maxTotalThreadsPerThreadgroup",
  "allowReferencingUndefinedSymbols", "libraries", "error"
]

private def benignMetadataExact (j : Json) : Bool :=
  let libTypeOk := match jGet? j "libraryType" with
    | none | some .null => true
    | some v => asNat? v == some 0 || (asStr? v).any (fun s => s.trimAscii.toString.toLower == "executable")
  let loggingOk := match jGet? j "enableLogging" with
    | none | some .null | some (.bool _) => true
    | _ => false
  let maxTgsOk := match jGet? j "maxTotalThreadsPerThreadgroup" with
    | none | some .null => true
    | some v => asNat? v == some 0
  let undefOk := match jGet? j "allowReferencingUndefinedSymbols" with
    | none | some .null | some (.bool false) => true
    | _ => false
  let libsOk := match jGet? j "libraries" with
    | none | some .null => true
    | some (.arr a) => a.isEmpty
    | _ => false
  let errOk := match jGet? j "error" with
    | none | some .null => true
    | some (.str s) => s.isEmpty
    | _ => false
  libTypeOk && loggingOk && maxTgsOk && undefOk && libsOk && errOk

/-- Parse a recorded `compile_options` JSON object into `(Option CompileOptionsSpec, allExact)`.
    Accepts both snake_case and camelCase keys emitted by `interpose.m` (including benign macOS 15+
    metadata keys). `allExact` is `false` when any unmodeled compile option key, non-default
    metadata value, relaxed math mode, non-default optimization level, mismatched fp math setting,
    or malformed option value is present. -/
def compileOptionsOfJsonMap (j : Json) : Option CompileOptionsSpec × Bool :=
  match j with
  | .null => (none, true)
  | .obj kv =>
    let hasUnknown := kv.toList.any fun (k, _) => !knownCompileOptionKeys.contains k
    let mmExact := match jGet? j "mathMode" <|> jGet? j "math_mode" with
      | none | some .null => true
      | some v =>
        match asNat? v with
        | some 0 | some 2 => true
        | _ =>
          match asStr? v with
          | some s => let t := s.trimAscii.toString.toLower; t == "safe" || t == "fast"
          | none => false
    let optExact := match jGet? j "optimizationLevel" <|> jGet? j "optimization_level" with
      | none | some .null => true
      | some v => asNat? v == some 0 || (asStr? v).any (fun s => s.trimAscii.toString.toLower == "default")
    let fpFuncsOk (fm? : Option Bool) := match jGet? j "mathFloatingPointFunctions" <|> jGet? j "math_floating_point_functions" with
      | none | some .null => true
      | some v =>
        match asNat? v, fm? with
        | some 0, some true => true
        | some 1, some false => true
        | _, _ =>
          match asStr? v, fm? with
          | some s, some true => s.trimAscii.toString.toLower == "fast"
          | some s, some false => s.trimAscii.toString.toLower == "precise"
          | _, _ => false
    match CompileOptionsSpec.fromJson j with
    | .ok spec =>
      let exact := !hasUnknown && benignMetadataExact j && mmExact && optExact && fpFuncsOk spec.fastMath
      (some spec, exact)
    | .error _ => (none, false)
  | _ => (none, false)

/-- Parse a `{"0": {"type": "bool", "value": true}, ...}` JSON object into `(entries, allConverted)`.
    `allConverted` is `true` iff every entry in the JSON map converted cleanly with zero drops. -/
def functionConstantsOfJsonMap (j : Json) : List (Nat × FunctionConstantSpec) × Bool :=
  match j with
  | .null => ([], true)
  | .obj kv =>
    kv.toList.foldl (fun (acc, ok) (k, v) =>
      match k.toNat?, FunctionConstantSpec.fromJson v with
      | some idx, .ok fc => (acc ++ [(idx, fc)], ok)
      | _, _ => (acc, false)) ([], true)
  | _ => ([], false)

/-- Parse a `{"0": 128, ...}` JSON object into `(entries, allConverted)`.
    `allConverted` is `true` iff every entry in the JSON map converted cleanly with zero drops. -/
def tgMemOfJsonMap (j : Json) : List (Nat × Nat) × Bool :=
  match j with
  | .null => ([], true)
  | .obj kv =>
    kv.toList.foldl (fun (acc, ok) (k, v) =>
      match k.toNat?, asNat? v with
      | some idx, some sz => (acc ++ [(idx, sz)], ok)
      | _, _ => (acc, false)) ([], true)
  | _ => ([], false)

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

/-- Launch a workload under the interpose recorder via `airlean-metal-host --record`. -/
def runRecord (outPath : String) (dylib? : Option String) (cmd : List String)
    (explicitBin? : Option String := none)
    (quiet : Bool := false) (noSnapshot : Bool := false)
    (timeoutSec? : Option Nat := none) : IO (Except String Json) := do
  if cmd.isEmpty then return .error "runRecord: command must be non-empty"
  if timeoutSec? == some 0 then return .error "runRecord: --timeout must be positive"
  let dylibArgs : List String := dylib?.elim [] (fun d => ["--dylib", d])
  let quietArgs : List String := if quiet then ["--quiet"] else []
  let snapArgs : List String := if noSnapshot then ["--no-snapshot"] else []
  let timeoutArgs : List String := timeoutSec?.elim [] (fun t => ["--timeout", toString t])
  let args : Array String :=
    (["--record", outPath] ++ dylibArgs ++ quietArgs ++ snapArgs ++ timeoutArgs ++ ["--"] ++ cmd).toArray
  match ← runHostJson explicitBin? args with
  | .error e => pure (.error e)
  | .ok (j, stderr, exitCode) =>
    if exitCode == 0 && jBool j "ok" false then pure (.ok j)
    else
      let s := stderr.trimAscii.toString
      pure (.error ((jStrNE? j "error").getD <|
        if !s.isEmpty then s else s!"airlean-metal-host --record exited with status {exitCode}"))

/-! ### Persistent `--serve` worker & pool (local `Std.Mutex`, zero global `initialize`) -/

private abbrev ServeChild :=
  IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }

private structure LiveServeProc where
  child : ServeChild
  stdin : IO.FS.Handle

/-- Single persistent `airlean-metal-host --serve [--shader-validation]` client guarded by a local
`Std.Mutex`. Spawns lazily on first request, serializes NDJSON request/response lines, and resets
fail-closed on EOF/crash/I/O error so the next request spawns a fresh supervisor. -/
structure ServeWorker where
  explicitBin? : Option String
  extraCandidates : List System.FilePath
  shaderValidation : Bool
  proc : Std.Mutex (Option LiveServeProc)

/-- Pair of persistent Metal host servers: one with `--shader-validation` enabled and one plain
(for warm nondeterminism / readback replays). Created locally per pipeline run; call `close` in a
`finally` block to reap child supervisors cleanly. -/
structure ServePool where
  valWorker : ServeWorker
  plainWorker : ServeWorker

private def shutdownServeChild (child : ServeChild) : IO (Except String UInt32) := do
  let mut waited : Nat := 0
  while waited < 6000 do
    let pollRes : Except String (Option UInt32) ←
      try pure (Except.ok (← child.tryWait)) catch e => pure (Except.error e.toString)
    match pollRes with
    | .ok (some rc) => return .ok rc
    | .ok none =>
      IO.sleep 10
      waited := waited + 10
    | .error _ => break
  let _ : Except String Unit ←
    try pure (Except.ok (← child.kill)) catch e => pure (Except.error e.toString)
  try pure (Except.ok (← child.wait)) catch e => pure (Except.error e.toString)

private def spawnServeProc (explicitBin? : Option String) (extraCandidates : List System.FilePath)
    (shaderValidation : Bool) : IO (Except String LiveServeProc) := do
  match ← locateMetalHost explicitBin? extraCandidates with
  | none => pure (.error missingHostErr)
  | some hostBin =>
    let args : Array String := if shaderValidation then #["--serve", "--shader-validation"] else #["--serve"]
    try
      let rawChild ← IO.Process.spawn {
        cmd := hostBin.toString
        args
        stdin := .piped
        stdout := .piped
        stderr := .null
      }
      let (stdin, child) ← rawChild.takeStdin
      pure (.ok { child, stdin })
    catch e =>
      pure (.error s!"failed to spawn airlean-metal-host --serve: {e}")

/-- Create a new lazy persistent `ServeWorker` with a fresh local `Std.Mutex`. -/
def ServeWorker.new (shaderValidation : Bool) (explicitBin? : Option String := none)
    (extraCandidates : List System.FilePath := []) : IO ServeWorker := do
  let proc ← Std.Mutex.new (none : Option LiveServeProc)
  pure { explicitBin?, extraCandidates, shaderValidation, proc }

/-- Gracefully close a `ServeWorker` by closing its stdin pipe (EOF) and reaping the child. -/
def ServeWorker.close (w : ServeWorker) : IO Unit := do
  let child? : Option ServeChild ← w.proc.atomically do
    match ← get with
    | none => pure none
    | some live =>
      set (none : Option LiveServeProc)
      pure (some live.child)
  match child? with
  | none => pure ()
  | some child =>
    let _ ← shutdownServeChild child
    pure ()

/-- Send one `ReplaySpec` as NDJSON to the persistent `--serve` worker and parse its JSON reply.
On EOF, broken pipe, I/O error, or malformed JSON, drops and reaps the broken worker process
fail-closed so the next call spawns a fresh worker cleanly. -/
def ServeWorker.replay (w : ServeWorker) (spec : ReplaySpec) : IO (Except String ReplayResult) := do
  let payload := spec.toJson.compress ++ "\n"
  let (res, brokenChild?) : Except String ReplayResult × Option ServeChild ← w.proc.atomically do
    let live ← match ← get with
      | some p => pure p
      | none =>
        match ← spawnServeProc w.explicitBin? w.extraCandidates w.shaderValidation with
        | .ok p =>
          set (some p)
          pure p
        | .error e => return (.error e, none)
    let lineRes : Except String String ← try
        live.stdin.putStr payload
        live.stdin.flush
        let line ← live.child.stdout.getLine
        pure (.ok line)
      catch e =>
        pure (.error s!"airlean-metal-host --serve I/O error: {e}")
    match lineRes with
    | .error e =>
      set (none : Option LiveServeProc)
      return (.error e, some live.child)
    | .ok line =>
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then
        set (none : Option LiveServeProc)
        return (.error "airlean-metal-host --serve closed stdout unexpectedly (EOF)", some live.child)
      match parseHostJsonStdout trimmed with
      | .error e =>
        set (none : Option LiveServeProc)
        return (.error s!"invalid JSON from airlean-metal-host --serve: {e}", some live.child)
      | .ok j =>
        match ReplayResult.fromJson j with
        | .error e =>
          set (none : Option LiveServeProc)
          return (.error s!"invalid ReplayResult JSON from airlean-metal-host --serve: {e}", some live.child)
        | .ok rr =>
          return (.ok rr, none)
  match brokenChild? with
  | none => pure res
  | some child =>
    let _ ← shutdownServeChild child
    pure res

/-- Create a local `ServePool` containing a validation worker and a plain replay worker. -/
def ServePool.new (explicitBin? : Option String := none)
    (extraCandidates : List System.FilePath := []) : IO ServePool := do
  let valWorker ← ServeWorker.new true explicitBin? extraCandidates
  let plainWorker ← ServeWorker.new false explicitBin? extraCandidates
  pure { valWorker, plainWorker }

/-- Execute a replay request on the persistent `--serve --shader-validation` worker. -/
def ServePool.replayVal (pool : ServePool) (spec : ReplaySpec) : IO (Except String ReplayResult) :=
  pool.valWorker.replay { spec with shaderValidation := true }

/-- Execute a replay request on the persistent plain `--serve` worker. -/
def ServePool.replayPlain (pool : ServePool) (spec : ReplaySpec) : IO (Except String ReplayResult) :=
  pool.plainWorker.replay { spec with shaderValidation := false }

/-- Close and reap both persistent workers in the `ServePool`. -/
def ServePool.close (pool : ServePool) : IO Unit := do
  pool.valWorker.close
  pool.plainWorker.close

end AIRLean.Native.MetalHost
