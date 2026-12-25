import Lean.Data.Json
import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Apple Metal Toolchain Driver (`AIRLean.Native.MetalToolchain`)

Pure Lean 4 argument builders, diagnostic classifiers, textual AIR kernel-name
extractor, and `IO.Process` wrappers around Apple's Metal CLI toolchain
(`xcrun -sdk macosx metal`, `metal-opt`, `metal-objdump`, `metallib`).

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI attributes,
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Headline proved theorems
* `buildMetalArgs_contains_emit_llvm` — compiling with `emitLLVM = true` includes
  both `"-S"` and `"-emit-llvm"`.
* `buildMetalArgs_fastMath_flag` — `opts.fastMath` controls `"-ffast-math"` vs `"-fno-fast-math"`.
* `buildMetalArgs_contains_io` — `buildMetalArgs` always includes both `srcPath` and `outPath`.
* `buildMetallibArgs_contains_output` — `buildMetallibArgs` always passes `"-o"` and `outPath`.
* `buildDisasmArgs_metallib_flag` — `buildDisasmArgs` with `isMetallib = true` passes `"--metallib"`.
* `isMissingToolchainError_sound` — `isMissingToolchainError` holds iff some marker in
  `missingToolchainMarkers` occurs in `stderr`.
* `isMissingToolchainError_empty` — empty stderr is never classified as a missing toolchain error.
* `extractKernelNamesFromLL_empty` — empty AIR text yields no kernel names.
-/

namespace AIRLean.Native.MetalToolchain
open Lean

/-- Options controlling Apple Metal shader compilation (`xcrun -sdk macosx metal`). -/
structure CompileOpts where
  std : Option String := none
  fastMath : Bool := false
  defines : List (String × Option String) := []
  includes : List String := []
  extraFlags : List String := []
  optLevel : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Paths of intermediate and final artifacts produced by a toolchain invocation. -/
structure CompileArtifacts where
  airPath : Option String := none
  llPath : Option String := none
  metallibPath : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Probe result describing availability and version of Apple's Metal CLI toolchain. -/
structure ToolchainStatus where
  available : Bool
  xcrunPath : Option String := none
  metalVersion : Option String := none
  error? : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

private def optStrToJson : Option String → Json
  | some s => .str s
  | none => .null

def CompileArtifacts.toJson (a : CompileArtifacts) : Json :=
  Json.mkObj [
    ("air_path", optStrToJson a.airPath),
    ("ll_path", optStrToJson a.llPath),
    ("metallib_path", optStrToJson a.metallibPath)
  ]

def ToolchainStatus.toJson (s : ToolchainStatus) : Json :=
  Json.mkObj [
    ("available", .bool s.available),
    ("xcrun_path", optStrToJson s.xcrunPath),
    ("metal_version", optStrToJson s.metalVersion),
    ("error", optStrToJson s.error?)
  ]

/-! ### Pure argument builders -/

/-- Normalize an MSL standard string (e.g. `"3.1"`, `"metal3.1"`, `"-std=metal3.1"`)
into a `-std=...` compiler flag. -/
def normalizeStdFlag (std : String) : String :=
  let s := std.trimAscii.toString
  if s.startsWith "-std=" then s
  else if s.startsWith "metal" || s.startsWith "macos-metal" || s.startsWith "ios-metal" then
    "-std=" ++ s
  else
    "-std=metal" ++ s

/-- Normalize an optimization level string (e.g. `"O2"` or `"-O2"`). -/
def normalizeOptFlag (opt : String) : String :=
  let s := opt.trimAscii.toString
  if s.startsWith "-" then s else "-" ++ s

/-- Format a preprocessor define `(name, val?)` into `-DNAME` or `-DNAME=VAL`. -/
def formatDefineFlag (d : String × Option String) : String :=
  match d.2 with
  | some v => "-D" ++ d.1 ++ "=" ++ v
  | none => "-D" ++ d.1

/-- Build the `xcrun` argument vector for invoking `metal` on `srcPath` producing `outPath`. -/
def buildMetalArgs (srcPath outPath : String) (opts : CompileOpts := {})
    (emitLLVM : Bool := true) : List String :=
  let base : List String := ["-sdk", "macosx", "metal", "-x", "metal"]
  let modeFlags : List String := if emitLLVM then ["-S", "-emit-llvm", "-c"] else ["-c"]
  let mathFlag : List String := [if opts.fastMath then "-ffast-math" else "-fno-fast-math"]
  let stdFlags : List String := match opts.std with
    | some s => if s.trimAscii.toString.isEmpty then [] else [normalizeStdFlag s]
    | none => []
  let optFlags : List String := match opts.optLevel with
    | some o => if o.trimAscii.toString.isEmpty then [] else [normalizeOptFlag o]
    | none => []
  let incFlags : List String := opts.includes.map (fun d => "-I" ++ d)
  let defFlags : List String := opts.defines.map formatDefineFlag
  base ++ modeFlags ++ mathFlag ++ stdFlags ++ optFlags ++ incFlags ++ defFlags ++
    opts.extraFlags ++ [srcPath, "-o", outPath]

/-- Build the `xcrun` argument vector for disassembling `.metallib` (`metal-objdump`)
or `.air`/`.bc` (`metal-opt -S`). -/
def buildDisasmArgs (inputPath : String) (outPath? : Option String := none)
    (isMetallib : Bool := false) : List String :=
  if isMetallib then
    ["-sdk", "macosx", "metal-objdump", "--metallib", "-d", inputPath]
  else
    let outArgs : List String := match outPath? with
      | some o => ["-o", o]
      | none => []
    ["-sdk", "macosx", "metal-opt", "-S", inputPath] ++ outArgs

/-- Build the `xcrun` argument vector for packaging `.air` files into a `.metallib`. -/
def buildMetallibArgs (airPaths : List String) (outPath : String) : List String :=
  ["-sdk", "macosx", "metallib"] ++ airPaths ++ ["-o", outPath]

/-- Build the `xcrun` argument vector for linking multiple `.air` modules with optional flags. -/
def buildLinkArgs (inputs : List String) (outPath : String)
    (extraFlags : List String := []) : List String :=
  ["-sdk", "macosx", "metallib"] ++ extraFlags ++ inputs ++ ["-o", outPath]

/-! ### Pure missing-toolchain classifier and AIR kernel-name extractor -/

/-- Canonical stderr substrings emitted by `xcrun` / `xcode-select` when Apple's
Metal CLI toolchain is unavailable or not installed. -/
def missingToolchainMarkers : List String := [
  "unable to find utility \"metal\"",
  "unable to find utility \"metallib\"",
  "unable to find utility \"metal-opt\"",
  "unable to find utility \"metal-objdump\"",
  "cannot execute tool 'metal'",
  "cannot execute tool 'metallib'",
  "Metal Toolchain",
  "downloadComponent MetalToolchain",
  "xcode-select: error",
  "No developer directory",
  "not a developer tool or in PATH",
  "missing xcrun"
]

/-- Return `true` when `stderr` indicates Apple's Metal CLI toolchain is missing. -/
def isMissingToolchainError (stderr : String) : Bool :=
  if stderr.isEmpty then false
  else missingToolchainMarkers.any (fun m => stderr.contains m)

private def isLlvmIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

private def takeQuotedChars : List Char → List Char
  | [] => []
  | '"' :: _ => []
  | c :: cs => c :: takeQuotedChars cs

private def takeIdentChars : List Char → List Char
  | [] => []
  | c :: cs => if isLlvmIdentChar c then c :: takeIdentChars cs else []

private def extractSymbolAfterAt : List Char → Option String
  | [] => none
  | '@' :: '"' :: rest =>
    let name := String.ofList (takeQuotedChars rest)
    if name.isEmpty then none else some name
  | '@' :: rest =>
    let name := String.ofList (takeIdentChars rest)
    if name.isEmpty then none else some name
  | _ :: rest => extractSymbolAfterAt rest

private def parseKernelRefList (line : String) : Option (List String) :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "!air.kernel" then none
  else
    match trimmed.splitOn "!{" with
    | _ :: rest :: _ =>
      let body := match rest.splitOn "}" with
        | b :: _ => b
        | [] => rest
      let refs := (body.splitOn ",").filterMap fun tok =>
        let t := tok.trimAscii.toString
        if t.startsWith "!" && t.length > 1 then some t else none
      some refs
    | _ => none

private def parseMetadataBinding (line : String) : Option (String × String) :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "!" then none
  else
    match trimmed.splitOn " = " with
    | lhs :: rhs :: rest =>
      let key := lhs.trimAscii.toString
      if key.startsWith "!" && key.length > 1 then
        some (key, String.intercalate " = " (rhs :: rest))
      else
        none
    | _ => none

private def findMetadataRhs (bindings : List (String × String)) (key : String) : Option String :=
  match bindings with
  | [] => none
  | (k, v) :: rest => if k == key then some v else findMetadataRhs rest key

/-- Extract Metal compute kernel names listed in `!air.kernel` metadata from textual AIR `.ll`. -/
def extractKernelNamesFromLL (llText : String) : List String :=
  if llText.isEmpty then
    []
  else
    let lines := llText.splitOn "\n"
    let kernelRefs : List String := (lines.filterMap parseKernelRefList).flatten
    if kernelRefs.isEmpty then
      []
    else
      let bindings := lines.filterMap parseMetadataBinding
      kernelRefs.filterMap fun ref =>
        match findMetadataRhs bindings ref with
        | some rhs => extractSymbolAfterAt rhs.toList
        | none => none

/-! ### Proved properties -/

/-- Compiling with `emitLLVM = true` always includes both `"-S"` and `"-emit-llvm"`. -/
theorem buildMetalArgs_contains_emit_llvm (srcPath outPath : String) (opts : CompileOpts) :
    "-S" ∈ buildMetalArgs srcPath outPath opts true ∧
    "-emit-llvm" ∈ buildMetalArgs srcPath outPath opts true := by
  unfold buildMetalArgs
  simp

/-- `opts.fastMath` precisely controls whether `"-ffast-math"` or `"-fno-fast-math"` is emitted. -/
theorem buildMetalArgs_fastMath_flag (srcPath outPath : String) (opts : CompileOpts) (emitLLVM : Bool) :
    (opts.fastMath = true → "-ffast-math" ∈ buildMetalArgs srcPath outPath opts emitLLVM) ∧
    (opts.fastMath = false → "-fno-fast-math" ∈ buildMetalArgs srcPath outPath opts emitLLVM) := by
  constructor
  · intro h
    unfold buildMetalArgs
    simp [h]
  · intro h
    unfold buildMetalArgs
    simp [h]

/-- `buildMetalArgs` always contains both `srcPath` and `outPath`. -/
theorem buildMetalArgs_contains_io (srcPath outPath : String) (opts : CompileOpts) (emitLLVM : Bool) :
    srcPath ∈ buildMetalArgs srcPath outPath opts emitLLVM ∧
    outPath ∈ buildMetalArgs srcPath outPath opts emitLLVM := by
  unfold buildMetalArgs
  simp

/-- `buildMetallibArgs` always passes `"-o"` and `outPath`. -/
theorem buildMetallibArgs_contains_output (airPaths : List String) (outPath : String) :
    "-o" ∈ buildMetallibArgs airPaths outPath ∧ outPath ∈ buildMetallibArgs airPaths outPath := by
  unfold buildMetallibArgs
  simp

/-- `buildDisasmArgs` in metallib mode always passes `"--metallib"` and `inputPath`. -/
theorem buildDisasmArgs_metallib_flag (inputPath : String) (outPath? : Option String) :
    "--metallib" ∈ buildDisasmArgs inputPath outPath? true ∧
    inputPath ∈ buildDisasmArgs inputPath outPath? true := by
  unfold buildDisasmArgs
  simp

/-- Soundness and completeness of `isMissingToolchainError` with respect to `missingToolchainMarkers`. -/
theorem isMissingToolchainError_sound (stderr : String) :
    isMissingToolchainError stderr = true ↔
      stderr.isEmpty = false ∧ ∃ m ∈ missingToolchainMarkers, stderr.contains m = true := by
  unfold isMissingToolchainError
  cases h : stderr.isEmpty with
  | true => simp
  | false => simp [List.any_eq_true]

/-- Empty stderr is never classified as a missing toolchain error. -/
theorem isMissingToolchainError_empty :
    isMissingToolchainError "" = false := rfl

/-- Empty AIR text contains no kernel names. -/
theorem extractKernelNamesFromLL_empty :
    extractKernelNamesFromLL "" = [] := rfl

/-! ### `IO.Process` toolchain runners -/

private def firstNonEmptyLine (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun l =>
    let t := l.trimAscii.toString
    if t.isEmpty then none else some t

private def fileStemOrDefault (path : String) (fallback : String := "kernel") : String :=
  match (System.FilePath.mk path).fileStem with
  | some s => if s.isEmpty then fallback else s
  | none => fallback

private def shortSourceHash (source : String) : String :=
  let hex := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash source.toUTF8)
  (hex.take 16).toString

private def runXcrun (args : List String) : IO (Except String (String × String)) := do
  try
    let out ← IO.Process.output {
      cmd := "xcrun"
      args := args.toArray
    }
    if out.exitCode == 0 then
      pure (.ok (out.stdout, out.stderr))
    else
      let detail :=
        if !out.stderr.trimAscii.toString.isEmpty then out.stderr.trimAscii.toString
        else if !out.stdout.trimAscii.toString.isEmpty then out.stdout.trimAscii.toString
        else s!"xcrun exited with status {out.exitCode}"
      pure (.error detail)
  catch e =>
    pure (.error s!"failed to run xcrun: {e}")

/-- Probe whether `xcrun` and Apple's `metal` compiler are installed and runnable. -/
def probeToolchain : IO ToolchainStatus := do
  let xcrunPath? : Option String ←
    try
      let w ← IO.Process.output { cmd := "which", args := #["xcrun"] }
      if w.exitCode == 0 then
        pure (firstNonEmptyLine w.stdout)
      else
        pure none
    catch _ =>
      pure none
  match ← runXcrun ["-sdk", "macosx", "metal", "--version"] with
  | .ok (stdout, stderr) =>
    let ver := firstNonEmptyLine stdout <|> firstNonEmptyLine stderr
    pure {
      available := true
      xcrunPath := xcrunPath? <|> some "/usr/bin/xcrun"
      metalVersion := ver
      error? := none
    }
  | .error e =>
    pure {
      available := false
      xcrunPath := xcrunPath?
      metalVersion := none
      error? := some e
    }

/-- Compile a `.metal` file to textual AIR `.ll` inside `outDir`.
First invokes `xcrun -sdk macosx metal -S -emit-llvm -c`; if direct `-emit-llvm` fails
for non-missing-toolchain reasons, falls back to `.air` + `metal-opt -S`. -/
def compileMetalToLL (srcPath : String) (outDir : String) (opts : CompileOpts := {}) :
    IO (Except String String) := do
  let dstDir := System.FilePath.mk outDir
  try
    IO.FS.createDirAll dstDir
  catch e =>
    return .error s!"cannot create output directory '{outDir}': {e}"
  let stem := fileStemOrDefault srcPath
  let llPath := (dstDir / s!"{stem}.ll").toString
  let args := buildMetalArgs srcPath llPath opts true
  match ← runXcrun args with
  | .ok _ => pure (.ok llPath)
  | .error firstErr =>
    if isMissingToolchainError firstErr then
      pure (.error firstErr)
    else
      -- Fallback: compile to .air bitcode and disassemble via `metal-opt -S`
      let airPath := (dstDir / s!"{stem}.air").toString
      let airArgs := buildMetalArgs srcPath airPath opts false
      match ← runXcrun airArgs with
      | .error _ => pure (.error firstErr)
      | .ok _ =>
        let disArgs := buildDisasmArgs airPath (some llPath) false
        match ← runXcrun disArgs with
        | .ok _ => pure (.ok llPath)
        | .error disErr => pure (.error s!"{firstErr}; fallback metal-opt failed: {disErr}")

/-- Compile a `.metal` file into a `.metallib` at `outPath`. -/
def compileMetalToMetallib (srcPath : String) (outPath : String) (opts : CompileOpts := {}) :
    IO (Except String String) := do
  let outFp := System.FilePath.mk outPath
  match outFp.parent with
  | some parentDir =>
    try IO.FS.createDirAll parentDir catch e =>
      return .error s!"cannot create parent directory '{parentDir}': {e}"
  | none => pure ()
  let tmpDir ← IO.FS.createTempDir
  try
    let airPath := (tmpDir / "module.air").toString
    let compileArgs := buildMetalArgs srcPath airPath opts false
    match ← runXcrun compileArgs with
    | .error e => pure (.error e)
    | .ok _ =>
      let libArgs := buildMetallibArgs [airPath] outPath
      match ← runXcrun libArgs with
      | .error e => pure (.error e)
      | .ok _ => pure (.ok outPath)
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Disassemble an Apple `.metallib` into textual AIR `.ll` inside `outDir`. -/
def disassembleMetallibToLL (metallibPath : String) (outDir : String) :
    IO (Except String String) := do
  let dstDir := System.FilePath.mk outDir
  try
    IO.FS.createDirAll dstDir
  catch e =>
    return .error s!"cannot create output directory '{outDir}': {e}"
  let stem := fileStemOrDefault metallibPath "library"
  let llPath := dstDir / s!"{stem}.ll"
  let disArgs := buildDisasmArgs metallibPath none true
  match ← runXcrun disArgs with
  | .error e => pure (.error e)
  | .ok (stdout, _) =>
    try
      IO.FS.writeFile llPath stdout
      pure (.ok llPath.toString)
    catch e =>
      pure (.error s!"failed to write disassembled AIR '{llPath}': {e}")

/-- Write inline MSL `source` to a content-hashed `.metal` file inside `outDir`
and compile it to textual AIR `.ll`. -/
def compileSourceTextToLL (source : String) (outDir : String) (opts : CompileOpts := {}) :
    IO (Except String String) := do
  let dstDir := System.FilePath.mk outDir
  try
    IO.FS.createDirAll dstDir
  catch e =>
    return .error s!"cannot create output directory '{outDir}': {e}"
  let tag := shortSourceHash source
  let srcPath := dstDir / s!"src_{tag}.metal"
  try
    IO.FS.writeFile srcPath source
  catch e =>
    return .error s!"failed to write temporary MSL source '{srcPath}': {e}"
  compileMetalToLL srcPath.toString outDir opts

end AIRLean.Native.MetalToolchain
