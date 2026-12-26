/-!
# Pure Lean 4 Apple Metal Toolchain Driver (`AIRLean.Native.MetalToolchain`)

Pure Lean 4 argument builders, diagnostic classifiers, textual AIR kernel-name
extractor, and `IO.Process` wrappers around Apple's Metal CLI toolchain
(`xcrun -sdk macosx metal`, `metal-opt`, `metal-objdump`, `metallib`).

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI attributes,
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

namespace AIRLean.Native.MetalToolchain

/-- Options controlling Apple Metal shader compilation (`xcrun -sdk macosx metal`). -/
structure CompileOpts where
  std : Option String := none
  fastMath : Bool := false
  defines : List (String × Option String) := []
  includes : List String := []
  extraFlags : List String := []
  optLevel : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Pure argument builders -/

/-- Normalize an MSL standard string (e.g. `"3.1"`, `"metal3.1"`, `"-std=metal3.1"`)
into a `-std=...` compiler flag. -/
def normalizeStdFlag (std : String) : String :=
  let s := std.trimAscii.toString
  if s.startsWith "-std=" then s
  else if s.startsWith "metal" || s.startsWith "macos-metal" || s.startsWith "ios-metal" then "-std=" ++ s
  else "-std=metal" ++ s

/-- Normalize an optimization level string (e.g. `"O2"` or `"-O2"`). -/
def normalizeOptFlag (opt : String) : String :=
  let s := opt.trimAscii.toString
  if s.startsWith "-" then s else "-" ++ s

/-- Format a preprocessor define `(name, val?)` into `-DNAME` or `-DNAME=VAL`. -/
def formatDefineFlag (d : String × Option String) : String :=
  match d.2 with | some v => s!"-D{d.1}={v}" | none => s!"-D{d.1}"

private def optNonEmptyFlag (opt? : Option String) (fmt : String → String) : List String :=
  match opt? with
  | some s => if s.trimAscii.toString.isEmpty then [] else [fmt s]
  | none => []

/-- Build the `xcrun` argument vector for invoking `metal` on `srcPath` producing `outPath`. -/
def buildMetalArgs (srcPath outPath : String) (opts : CompileOpts := {})
    (emitLLVM : Bool := true) : List String :=
  ["-sdk", "macosx", "metal", "-x", "metal"] ++
  (if emitLLVM then ["-S", "-emit-llvm", "-c"] else ["-c"]) ++
  [if opts.fastMath then "-ffast-math" else "-fno-fast-math"] ++
  optNonEmptyFlag opts.std normalizeStdFlag ++
  optNonEmptyFlag opts.optLevel normalizeOptFlag ++
  opts.includes.map ("-I" ++ ·) ++
  opts.defines.map formatDefineFlag ++
  opts.extraFlags ++ [srcPath, "-o", outPath]

/-- Build the `xcrun` argument vector for disassembling `.metallib` (`metal-objdump`)
or `.air`/`.bc` (`metal-opt -S`). -/
def buildDisasmArgs (inputPath : String) (outPath? : Option String := none)
    (isMetallib : Bool := false) : List String :=
  if isMetallib then
    ["-sdk", "macosx", "metal-objdump", "--metallib", "-d", inputPath]
  else
    ["-sdk", "macosx", "metal-opt", "-S", inputPath] ++ outPath?.elim [] (fun o => ["-o", o])

/-- Build the `xcrun` argument vector for packaging `.air` files into a `.metallib`. -/
def buildMetallibArgs (airPaths : List String) (outPath : String) : List String :=
  ["-sdk", "macosx", "metallib"] ++ airPaths ++ ["-o", outPath]

/-! ### Pure missing-toolchain classifier and AIR kernel-name extractor -/

/-- Canonical stderr substrings emitted by `xcrun` / `xcode-select` when Apple's
Metal CLI toolchain is unavailable or not installed. -/
def missingToolchainMarkers : List String := [
  "unable to find utility \"metal\"", "unable to find utility \"metallib\"",
  "unable to find utility \"metal-opt\"", "unable to find utility \"metal-objdump\"",
  "cannot execute tool 'metal'", "cannot execute tool 'metallib'",
  "Metal Toolchain", "downloadComponent MetalToolchain",
  "xcode-select: error", "No developer directory",
  "not a developer tool or in PATH", "missing xcrun"
]

/-- Return `true` when `stderr` indicates Apple's Metal CLI toolchain is missing. -/
def isMissingToolchainError (stderr : String) : Bool :=
  !stderr.isEmpty && missingToolchainMarkers.any (stderr.contains ·)

private def isLlvmIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

private def extractSymbolAfterAt : List Char → Option String
  | [] => none
  | '@' :: '"' :: rest =>
    let name := String.ofList (rest.takeWhile (· != '"'))
    if name.isEmpty then none else some name
  | '@' :: rest =>
    let name := String.ofList (rest.takeWhile isLlvmIdentChar)
    if name.isEmpty then none else some name
  | _ :: rest => extractSymbolAfterAt rest

private def parseKernelRefList (line : String) : Option (List String) :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "!air.kernel" then none
  else match trimmed.splitOn "!{" with
    | _ :: rest :: _ =>
      let body := (rest.splitOn "}").headD rest
      some <| (body.splitOn ",").filterMap fun tok =>
        let t := tok.trimAscii.toString
        if t.startsWith "!" && t.length > 1 then some t else none
    | _ => none

private def parseMetadataBinding (line : String) : Option (String × String) :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "!" then none
  else match trimmed.splitOn " = " with
    | lhs :: rhs :: rest =>
      let key := lhs.trimAscii.toString
      if key.startsWith "!" && key.length > 1 then some (key, String.intercalate " = " (rhs :: rest))
      else none
    | _ => none

/-- Extract Metal compute kernel names listed in `!air.kernel` metadata from textual AIR `.ll`. -/
def extractKernelNamesFromLL (llText : String) : List String :=
  if llText.isEmpty then []
  else
    let lines := llText.splitOn "\n"
    let kernelRefs := (lines.filterMap parseKernelRefList).flatten
    if kernelRefs.isEmpty then []
    else
      let bindings := lines.filterMap parseMetadataBinding
      kernelRefs.filterMap fun ref =>
        (bindings.find? (·.1 == ref)).bind fun (_, rhs) => extractSymbolAfterAt rhs.toList

/-! ### Proved properties -/

/-- Compiling with `emitLLVM = true` always includes both `"-S"` and `"-emit-llvm"`. -/
theorem buildMetalArgs_contains_emit_llvm (srcPath outPath : String) (opts : CompileOpts) :
    "-S" ∈ buildMetalArgs srcPath outPath opts true ∧
    "-emit-llvm" ∈ buildMetalArgs srcPath outPath opts true := by
  simp [buildMetalArgs]

/-- `opts.fastMath` precisely controls whether `"-ffast-math"` or `"-fno-fast-math"` is emitted. -/
theorem buildMetalArgs_fastMath_flag (srcPath outPath : String) (opts : CompileOpts) (emitLLVM : Bool) :
    (opts.fastMath = true → "-ffast-math" ∈ buildMetalArgs srcPath outPath opts emitLLVM) ∧
    (opts.fastMath = false → "-fno-fast-math" ∈ buildMetalArgs srcPath outPath opts emitLLVM) := by
  constructor <;> (intro h; simp [buildMetalArgs, h])

/-- `buildMetalArgs` always contains both `srcPath` and `outPath`. -/
theorem buildMetalArgs_contains_io (srcPath outPath : String) (opts : CompileOpts) (emitLLVM : Bool) :
    srcPath ∈ buildMetalArgs srcPath outPath opts emitLLVM ∧
    outPath ∈ buildMetalArgs srcPath outPath opts emitLLVM := by
  simp [buildMetalArgs]

/-- `buildMetallibArgs` always passes `"-o"` and `outPath`. -/
theorem buildMetallibArgs_contains_output (airPaths : List String) (outPath : String) :
    "-o" ∈ buildMetallibArgs airPaths outPath ∧ outPath ∈ buildMetallibArgs airPaths outPath := by
  simp [buildMetallibArgs]

/-- `buildDisasmArgs` in metallib mode always passes `"--metallib"` and `inputPath`. -/
theorem buildDisasmArgs_metallib_flag (inputPath : String) (outPath? : Option String) :
    "--metallib" ∈ buildDisasmArgs inputPath outPath? true ∧
    inputPath ∈ buildDisasmArgs inputPath outPath? true := by
  simp [buildDisasmArgs]

/-- Soundness and completeness of `isMissingToolchainError` with respect to `missingToolchainMarkers`. -/
theorem isMissingToolchainError_sound (stderr : String) :
    isMissingToolchainError stderr = true ↔
      stderr.isEmpty = false ∧ ∃ m ∈ missingToolchainMarkers, stderr.contains m = true := by
  simp [isMissingToolchainError, List.any_eq_true]

/-- Empty stderr is never classified as a missing toolchain error. -/
theorem isMissingToolchainError_empty : isMissingToolchainError "" = false := rfl

/-- Empty AIR text contains no kernel names. -/
theorem extractKernelNamesFromLL_empty : extractKernelNamesFromLL "" = [] := rfl

/-! ### `IO.Process` toolchain runners -/

private def fileStemOrDefault (path : String) (fallback : String := "kernel") : String :=
  match (System.FilePath.mk path).fileStem with
  | some s => if s.isEmpty then fallback else s
  | none => fallback

private def runXcrun (args : List String) : IO (Except String (String × String)) := do
  try
    let out ← IO.Process.output { cmd := "xcrun", args := args.toArray }
    if out.exitCode == 0 then pure (.ok (out.stdout, out.stderr))
    else
      let err := out.stderr.trimAscii.toString
      let outS := out.stdout.trimAscii.toString
      pure (.error (if !err.isEmpty then err else if !outS.isEmpty then outS else s!"xcrun exited with status {out.exitCode}"))
  catch e => pure (.error s!"failed to run xcrun: {e}")

/-- Compile a `.metal` file to textual AIR `.ll` inside `outDir`.
First invokes `xcrun -sdk macosx metal -S -emit-llvm -c`; if direct `-emit-llvm` fails
for non-missing-toolchain reasons, falls back to `.air` + `metal-opt -S`. -/
def compileMetalToLL (srcPath : String) (outDir : String) (opts : CompileOpts := {}) :
    IO (Except String String) := do
  let dstDir := System.FilePath.mk outDir
  try IO.FS.createDirAll dstDir catch e => return .error s!"cannot create output directory '{outDir}': {e}"
  let stem := fileStemOrDefault srcPath
  let llPath := (dstDir / s!"{stem}.ll").toString
  match ← runXcrun (buildMetalArgs srcPath llPath opts true) with
  | .ok _ => pure (.ok llPath)
  | .error firstErr =>
    if isMissingToolchainError firstErr then pure (.error firstErr)
    else
      let airPath := (dstDir / s!"{stem}.air").toString
      match ← runXcrun (buildMetalArgs srcPath airPath opts false) with
      | .error _ => pure (.error firstErr)
      | .ok _ =>
        match ← runXcrun (buildDisasmArgs airPath (some llPath) false) with
        | .ok _ => pure (.ok llPath)
        | .error disErr => pure (.error s!"{firstErr}; fallback metal-opt failed: {disErr}")

end AIRLean.Native.MetalToolchain
