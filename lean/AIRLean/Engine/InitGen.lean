/-!
# Pure Lean 4 Project-Type Detector, `.airlean.toml` Generator & CI Template Builder

Pure-computation core for `airlean init` (`airlean/cli/init_cmd.py`):
- Classifies a repository into `mlx`, `pytorch`, `llama_cpp`, `metal_standalone`, or `generic`
  from its file list and dependency list.
- Computes canonical `ProjectInfo` (project kind, detected frameworks, Metal files, suggested
  command, next command, display label).
- Deterministically renders `.airlean.toml` and a GitHub Actions `airlean.yml` workflow.

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.InitGen

/-- High-level project classification for `airlean init`. -/
inductive ProjectType where
  | mlx
  | pytorch
  | llama_cpp
  | metal_standalone
  | generic
  deriving Repr, DecidableEq, BEq, Inhabited

def ProjectType.toString : ProjectType → String
  | .mlx => "mlx"
  | .pytorch => "pytorch"
  | .llama_cpp => "llama_cpp"
  | .metal_standalone => "metal_standalone"
  | .generic => "generic"

instance : ToString ProjectType := ⟨ProjectType.toString⟩

def ProjectType.ofString? (s : String) : Option ProjectType :=
  match s.trimAscii.toString.toLower with
  | "mlx" => some .mlx
  | "pytorch" | "torch" => some .pytorch
  | "llama_cpp" | "llama.cpp" | "llama-cpp" | "ggml" => some .llama_cpp
  | "metal_standalone" | "metal" => some .metal_standalone
  | "generic" => some .generic
  | _ => none

/-- Pure input snapshot collected by the host before calling Lean. -/
structure ProjectInput where
  files : List String := []
  dependencies : List String := []
  hasPytest : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Structured detection result mirroring `airlean.cli.init_cmd.ProjectInfo`. -/
structure ProjectInfo where
  projectType : ProjectType
  kind : String
  frameworks : List String
  metalFiles : List String
  suggestedCommand : String
  nextCommand : String
  label : String
  deriving Repr, DecidableEq, BEq, Inhabited

/-! ## Pure string / filename helpers -/

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

/-- Extract base filename after the last `'/'`. -/
def baseName (path : String) : String :=
  match (path.splitOn "/").reverse with
  | [] => path
  | last :: _ => last

/-- True when `path` has no `'/'` separator (top-level entry). -/
def isRootFile (path : String) : Bool :=
  !(path.contains '/')

/-- True when `s` contains `needle` as a contiguous substring. -/
def hasSubstr (s needle : String) : Bool :=
  if needle.isEmpty then true
  else (s.splitOn needle).length > 1

/-- True when `text` contains a word-bounded token satisfying `pred`. -/
def hasWordMatching (text : String) (pred : String → Bool) : Bool :=
  let rec go (cs : List Char) (cur : List Char) : Bool :=
    match cs with
    | [] =>
      if cur.isEmpty then false
      else pred (String.ofList cur.reverse)
    | c :: rest =>
      if isWordChar c || c == '-' then
        go rest (c :: cur)
      else if cur.isEmpty then
        go rest []
      else if pred (String.ofList cur.reverse) then
        true
      else
        go rest []
  go text.toList []

def isMlxToken (tok : String) : Bool :=
  let t := toLowerAscii tok
  t == "mlx" || t.startsWith "mlx-" || t.startsWith "mlx_"

def isTorchToken (tok : String) : Bool :=
  let t := toLowerAscii tok
  t == "torch" || t == "pytorch" || t.startsWith "torch-" || t.startsWith "pytorch-"

def isPytestToken (tok : String) : Bool :=
  let t := toLowerAscii tok
  t == "pytest" || t.startsWith "pytest-"

def isLlamaToken (tok : String) : Bool :=
  let t := toLowerAscii tok
  t == "llama" || t == "llama_cpp" || t == "llama-cpp" || t == "llama-cpp-python" ||
    t == "ggml" || t.startsWith "llama-cpp" || t.startsWith "llama_cpp" || t.startsWith "ggml-"

def isLlamaFile (path : String) : Bool :=
  let low := toLowerAscii (baseName path)
  low == "llama.cpp" || low == "llama.h" || low == "ggml.c" || low == "ggml-metal.metal" ||
    low == "ggml-metal.m" || low.startsWith "ggml-metal" || low.endsWith ".gguf" ||
    hasSubstr (toLowerAscii path) "llama.cpp" || hasSubstr (toLowerAscii path) "ggml-metal"

def isMetalFile (path : String) : Bool :=
  let low := toLowerAscii path
  low.endsWith ".metal"

def isMetallibFile (path : String) : Bool :=
  let low := toLowerAscii path
  low.endsWith ".metallib"

def isPyManifest (path : String) : Bool :=
  if !isRootFile path then false
  else
    let name := baseName path
    name == "pyproject.toml" || name == "requirements.txt" ||
      name == "setup.py" || name == "pytest.ini"

def isXcodeEntry (path : String) : Bool :=
  isRootFile path && (path.endsWith ".xcodeproj" || path.endsWith ".xcworkspace")

/-- Insertion sort on `List String` (total, deterministic). -/
def sortStrings (xs : List String) : List String :=
  let rec insert (x : String) : List String → List String
    | [] => [x]
    | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
  xs.foldr insert []

/-- Deduplicate an already-sorted list of strings. -/
def dedupSorted : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

def canonicalStrings (xs : List String) : List String :=
  dedupSorted (sortStrings xs)

/-! ## Project detection -/

/-- Classify a project into one of the five canonical `ProjectType` variants. -/
def detectProject (inp : ProjectInput) : ProjectType :=
  let deps := canonicalStrings inp.dependencies
  let files := canonicalStrings inp.files
  let hasMlx := deps.any (fun d => hasWordMatching d isMlxToken)
  let hasTorch := deps.any (fun d => hasWordMatching d isTorchToken)
  let hasLlamaDep := deps.any (fun d => hasWordMatching d isLlamaToken)
  let hasLlamaFile := files.any isLlamaFile
  let hasMetal := files.any (fun f => isMetalFile f || isMetallibFile f)
  if hasMlx then
    .mlx
  else if hasTorch then
    .pytorch
  else if hasLlamaDep || hasLlamaFile then
    .llama_cpp
  else if hasMetal then
    .metal_standalone
  else
    .generic

def preferredPyEntries : List String :=
  ["train.py", "main.py", "run.py", "app.py"]

def firstPreferredPy (rootPy : List String) : Option String :=
  match preferredPyEntries.find? (fun p => rootPy.contains p) with
  | some p => some p
  | none => rootPy.head?

def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

/-- Compute full `ProjectInfo` matching `airlean.cli.init_cmd.detect_project`. -/
def detectProjectInfo (inp : ProjectInput) : ProjectInfo :=
  let ptype := detectProject inp
  let files := canonicalStrings inp.files
  let deps := canonicalStrings inp.dependencies
  let metalFiles := (files.filter isMetalFile).take 5
  let hasPyManifest := files.any isPyManifest
  let rootPyFiles := files.filter (fun f => isRootFile f && f.endsWith ".py")
  let hasPackageSwift := files.any (fun f => isRootFile f && f == "Package.swift")
  let hasXcode := files.any isXcodeEntry
  let hasCmake := files.any (fun f => isRootFile f && f == "CMakeLists.txt")
  let hasMlx := deps.any (fun d => hasWordMatching d isMlxToken)
  let hasTorch := deps.any (fun d => hasWordMatching d isTorchToken)
  let hasTestsDir := files.any (fun f =>
    f.startsWith "tests/test_" && f.endsWith ".py")
  let hasPytestDep := deps.any (fun d => hasWordMatching d isPytestToken)
  let hasPytestIni := files.any (fun f => isRootFile f && f == "pytest.ini")
  let hasPytest := inp.hasPytest || hasPytestIni || hasTestsDir || hasPytestDep
  let kind : String :=
    if hasPyManifest then "python"
    else if hasPackageSwift || hasXcode then "swift"
    else if hasCmake || ptype == .llama_cpp then "cmake"
    else if !rootPyFiles.isEmpty || ptype == .mlx || ptype == .pytorch then "python"
    else if !metalFiles.isEmpty || ptype == .metal_standalone then "metal"
    else "generic"
  let frameworks : List String :=
    if kind == "python" then
      (if hasMlx then ["mlx"] else []) ++
      (if hasTorch then ["pytorch"] else []) ++
      (if hasPytest then ["pytest"] else [])
    else []
  match kind with
  | "python" =>
    let label :=
      if frameworks.isEmpty then "Python"
      else s!"Python ({joinWith ", " frameworks})"
    let (suggestedCmd, nextCmd) :=
      if frameworks.contains "pytest" then
        ("pytest", "airlean check -- pytest")
      else
        match firstPreferredPy rootPyFiles with
        | some entry => (s!"python {entry}", s!"airlean check {entry}")
        | none => ("pytest", "airlean check -- pytest")
    { projectType := ptype, kind, frameworks, metalFiles,
      suggestedCommand := suggestedCmd, nextCommand := nextCmd, label }
  | "swift" =>
    let (suggestedCmd, nextCmd) :=
      if hasPackageSwift then
        (".build/debug/<YourTarget>", "swift build && airlean check -- .build/debug/<YourTarget>")
      else
        ("./build/Build/Products/Debug/<YourApp>",
         "xcodebuild build-for-testing -derivedDataPath build && airlean check -- ./build/Build/Products/Debug/<YourApp>")
    { projectType := ptype, kind, frameworks, metalFiles,
      suggestedCommand := suggestedCmd, nextCommand := nextCmd, label := "Swift / Xcode" }
  | "cmake" =>
    let label := if ptype == .llama_cpp then "CMake / C++ (llama.cpp)" else "CMake / C++"
    let (suggestedCmd, nextCmd) :=
      if ptype == .llama_cpp then
        ("./build/bin/test-backend-ops", "airlean check -- ./build/bin/test-backend-ops")
      else
        ("./build/test", "airlean check -- ./build/test")
    { projectType := ptype, kind, frameworks, metalFiles,
      suggestedCommand := suggestedCmd, nextCommand := nextCmd, label }
  | "metal" =>
    let firstMetal := metalFiles.headD "shaders.metal"
    { projectType := ptype, kind, frameworks, metalFiles,
      suggestedCommand := "./run_kernels",
      nextCommand := s!"airlean kernel {firstMetal} --list-kernels",
      label := "Metal shaders" }
  | _ =>
    { projectType := ptype, kind := "generic", frameworks, metalFiles,
      suggestedCommand := "./run_tests",
      nextCommand := "airlean doctor",
      label := "Generic" }

/-- Default `ProjectInfo` constructed directly from a `ProjectType`. -/
def defaultInfoForType : ProjectType → ProjectInfo
  | .mlx =>
    { projectType := .mlx, kind := "python", frameworks := ["mlx", "pytest"],
      metalFiles := [], suggestedCommand := "pytest",
      nextCommand := "airlean check -- pytest", label := "Python (mlx, pytest)" }
  | .pytorch =>
    { projectType := .pytorch, kind := "python", frameworks := ["pytorch", "pytest"],
      metalFiles := [], suggestedCommand := "pytest",
      nextCommand := "airlean check -- pytest", label := "Python (pytorch, pytest)" }
  | .llama_cpp =>
    { projectType := .llama_cpp, kind := "cmake", frameworks := [],
      metalFiles := ["ggml-metal.metal"],
      suggestedCommand := "./build/bin/test-backend-ops",
      nextCommand := "airlean check -- ./build/bin/test-backend-ops",
      label := "CMake / C++ (llama.cpp)" }
  | .metal_standalone =>
    { projectType := .metal_standalone, kind := "metal", frameworks := [],
      metalFiles := ["shaders.metal"],
      suggestedCommand := "./run_kernels",
      nextCommand := "airlean kernel shaders.metal --list-kernels",
      label := "Metal shaders" }
  | .generic =>
    { projectType := .generic, kind := "generic", frameworks := [],
      metalFiles := [], suggestedCommand := "./run_tests",
      nextCommand := "airlean doctor", label := "Generic" }

/-! ## `.airlean.toml` and GitHub Actions CI YAML rendering -/

def tomlHeader (label : String) : String :=
  "# AIRLean configuration (generated by `airlean init`; docs/usage.md#configuration).\n" ++
  s!"# Detected project: {label}\n" ++
  "fail-on = \"confirmed,definite\"\n"

/-- Render a valid `.airlean.toml` matching `airlean.cli.init_cmd.render_config`. -/
def renderAirleanToml (info : ProjectInfo) : String :=
  let checkBlock :=
    if info.kind == "python" || info.kind == "generic" then
      "\n[check]\n# quick = true\n# timeout = 300\n"
    else ""
  let kernelBlock :=
    if info.kind == "swift" || info.kind == "cmake" || info.kind == "metal" || !info.metalFiles.isEmpty then
      let watchLine :=
        if info.kind == "metal" || !info.metalFiles.isEmpty then "watch-interval = 0.5\n"
        else ""
      "\n[kernel]\nthreadgroups = \"all\"\n" ++ watchLine
    else ""
  tomlHeader info.label ++ checkBlock ++ kernelBlock

def ciBuildHint (info : ProjectInfo) : String :=
  match info.kind with
  | "cmake" =>
    "      # Build your CMake target before running AIRLean, e.g.:\n" ++
    "      # - run: cmake -B build && cmake --build build\n\n"
  | "swift" =>
    if info.suggestedCommand.startsWith ".build/" then
      "      # Build your Swift target first (avoid SIP-protected `/usr/bin/swift`; see docs/xcode.md):\n" ++
      "      # - run: swift build\n\n"
    else
      "      # Build your Xcode product first (avoid SIP-protected `/usr/bin/xcodebuild`; see docs/xcode.md):\n" ++
      "      # - run: xcodebuild build-for-testing -derivedDataPath build CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO\n\n"
  | "metal" =>
    "      # Replace `command` with the test harness that dispatches your Metal shaders.\n\n"
  | "python" =>
    "      # Install your project dependencies before running AIRLean.\n\n"
  | _ => ""

/-- Render a GitHub Actions `airlean.yml` workflow matching `airlean.cli.init_cmd.render_workflow`. -/
def renderCiYaml (info : ProjectInfo) : String :=
  "name: AIRLean Metal GPU Check\n" ++
  "\n" ++
  "on:\n" ++
  "  push:\n" ++
  "    branches: [main]\n" ++
  "  pull_request:\n" ++
  "\n" ++
  "permissions:\n" ++
  "  contents: read\n" ++
  "  security-events: write\n" ++
  "\n" ++
  "jobs:\n" ++
  "  airlean:\n" ++
  "    runs-on: macos-26\n" ++
  "    steps:\n" ++
  "      - uses: actions/checkout@v7\n" ++
  "\n" ++
  ciBuildHint info ++
  "      - name: Run AIRLean\n" ++
  "        uses: qwopqwop200/AIRLean@v1\n" ++
  "        with:\n" ++
  s!"          command: \"{info.suggestedCommand}\"\n" ++
  "          fail-on: \"confirmed,definite\"\n" ++
  "          upload-sarif: \"true\"\n" ++
  "          python-version: \"3.12\"\n"

/-! ## Headline Theorems -/

private theorem append_ne_empty_of_left {a b : String} (ha : a.length > 0) : a ++ b ≠ "" := by
  intro h
  have hlen : (a ++ b).length = 0 := by rw [h]; rfl
  rw [String.length_append] at hlen
  omega

/-- **Theorem `detectProject_deterministic`**: identical project inputs always classify to the
exact same `ProjectType`. -/
theorem detectProject_deterministic (a b : ProjectInput) (h : a = b) :
    detectProject a = detectProject b := by
  subst h
  rfl

/-- **Theorem `renderAirleanToml_nonempty`**: every rendered `.airlean.toml` is non-empty. -/
theorem renderAirleanToml_nonempty (info : ProjectInfo) :
    renderAirleanToml info ≠ "" := by
  unfold renderAirleanToml tomlHeader
  apply append_ne_empty_of_left
  simp only [String.length_append]
  have h0 : ("# AIRLean configuration (generated by `airlean init`; docs/usage.md#configuration).\n").length > 0 := by decide
  omega

/-- **Theorem `renderCiYaml_nonempty`**: every rendered GitHub Actions CI YAML is non-empty. -/
theorem renderCiYaml_nonempty (info : ProjectInfo) :
    renderCiYaml info ≠ "" := by
  unfold renderCiYaml
  apply append_ne_empty_of_left
  simp only [String.length_append]
  have h0 : ("name: AIRLean Metal GPU Check\n").length > 0 := by decide
  omega

end AIRLean.Engine.InitGen
