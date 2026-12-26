/-!
# Pure Lean 4 Project-Type Detector, `.airlean.toml` Generator & CI Template Builder (`AIRLean.Engine.InitGen`)
-/

namespace AIRLean.Engine.InitGen

inductive ProjectType where
  | mlx | pytorch | llama_cpp | metal_standalone | generic
  deriving Repr, DecidableEq, BEq, Inhabited

def ProjectType.toString : ProjectType → String
  | .mlx => "mlx" | .pytorch => "pytorch" | .llama_cpp => "llama_cpp"
  | .metal_standalone => "metal_standalone" | .generic => "generic"

instance : ToString ProjectType := ⟨ProjectType.toString⟩

def ProjectType.ofString? (s : String) : Option ProjectType :=
  match s.trimAscii.toString.toLower with
  | "mlx" => some .mlx
  | "pytorch" | "torch" => some .pytorch
  | "llama_cpp" | "llama.cpp" | "llama-cpp" | "ggml" => some .llama_cpp
  | "metal_standalone" | "metal" => some .metal_standalone
  | "generic" => some .generic
  | _ => none

structure ProjectInput where
  files : List String := []
  dependencies : List String := []
  hasPytest : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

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

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_'
def toLowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)
def baseName (path : String) : String := (path.splitOn "/").reverse.headD path
def isRootFile (path : String) : Bool := !path.contains '/'
def hasSubstr (s needle : String) : Bool := needle.isEmpty || (s.splitOn needle).length > 1

def hasWordMatching (text : String) (pred : String → Bool) : Bool :=
  let rec go : List Char → List Char → Bool
    | [], cur => !cur.isEmpty && pred (String.ofList cur.reverse)
    | c :: rest, cur =>
      if isWordChar c || c == '-' then go rest (c :: cur)
      else if cur.isEmpty then go rest []
      else pred (String.ofList cur.reverse) || go rest []
  go text.toList []

private def matchToken (exact prefixes : List String) (tok : String) : Bool :=
  let t := toLowerAscii tok
  exact.contains t || prefixes.any (t.startsWith ·)

private def isMlxTok := matchToken ["mlx"] ["mlx-", "mlx_"]
private def isTorchTok := matchToken ["torch", "pytorch"] ["torch-", "pytorch-"]
private def isPytestTok := matchToken ["pytest"] ["pytest-"]
private def isLlamaTok := matchToken ["llama", "llama_cpp", "llama-cpp", "llama-cpp-python", "ggml"] ["llama-cpp", "llama_cpp", "ggml-"]

private def isLlamaFile (path : String) : Bool :=
  let low := toLowerAscii (baseName path)
  let lowPath := toLowerAscii path
  ["llama.cpp", "llama.h", "ggml.c", "ggml-metal.metal", "ggml-metal.m"].contains low ||
    low.startsWith "ggml-metal" || low.endsWith ".gguf" ||
    hasSubstr lowPath "llama.cpp" || hasSubstr lowPath "ggml-metal"

private def isMetalFile (path : String) : Bool := (toLowerAscii path).endsWith ".metal"
private def isMetallibFile (path : String) : Bool := (toLowerAscii path).endsWith ".metallib"

private def isPyManifest (path : String) : Bool :=
  isRootFile path && ["pyproject.toml", "requirements.txt", "setup.py", "pytest.ini"].contains (baseName path)

private def isXcodeEntry (path : String) : Bool :=
  isRootFile path && (path.endsWith ".xcodeproj" || path.endsWith ".xcworkspace")

private def dedupSorted : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def canonicalStrings (xs : List String) : List String :=
  dedupSorted (xs.mergeSort (· ≤ ·))

/-! ## Project detection -/

def detectProjectInfo (inp : ProjectInput) : ProjectInfo :=
  let files := canonicalStrings inp.files
  let deps := canonicalStrings inp.dependencies
  let hasDep (p : String → Bool) := deps.any (hasWordMatching · p)
  let hasMlx := hasDep isMlxTok
  let hasTorch := hasDep isTorchTok
  let ptype : ProjectType :=
    if hasMlx then .mlx
    else if hasTorch then .pytorch
    else if hasDep isLlamaTok || files.any isLlamaFile then .llama_cpp
    else if files.any (fun f => isMetalFile f || isMetallibFile f) then .metal_standalone
    else .generic
  let metalFiles := (files.filter isMetalFile).take 5
  let rootPyFiles := files.filter fun f => isRootFile f && f.endsWith ".py"
  let hasPackageSwift := files.any fun f => isRootFile f && f == "Package.swift"
  let hasPytest := inp.hasPytest || files.any (fun f => isRootFile f && f == "pytest.ini") ||
    files.any (fun f => f.startsWith "tests/test_" && f.endsWith ".py") || hasDep isPytestTok
  let kind : String :=
    if files.any isPyManifest then "python"
    else if hasPackageSwift || files.any isXcodeEntry then "swift"
    else if files.any (fun f => isRootFile f && f == "CMakeLists.txt") || ptype == .llama_cpp then "cmake"
    else if !rootPyFiles.isEmpty || ptype == .mlx || ptype == .pytorch then "python"
    else if !metalFiles.isEmpty || ptype == .metal_standalone then "metal"
    else "generic"
  let frameworks : List String :=
    if kind == "python" then
      (if hasMlx then ["mlx"] else []) ++ (if hasTorch then ["pytorch"] else []) ++ (if hasPytest then ["pytest"] else [])
    else []
  let (suggestedCommand, nextCommand, label) :=
    match kind with
    | "python" =>
      let lbl := if frameworks.isEmpty then "Python" else s!"Python ({String.intercalate ", " frameworks})"
      if frameworks.contains "pytest" then ("pytest", "airlean check -- pytest", lbl)
      else match (["train.py", "main.py", "run.py", "app.py"].find? rootPyFiles.contains <|> rootPyFiles.head?) with
        | some e => (s!"python {e}", s!"airlean check {e}", lbl)
        | none => ("pytest", "airlean check -- pytest", lbl)
    | "swift" =>
      if hasPackageSwift then
        (".build/debug/<YourTarget>", "swift build && airlean check -- .build/debug/<YourTarget>", "Swift / Xcode")
      else
        ("./build/Build/Products/Debug/<YourApp>",
         "xcodebuild build-for-testing -derivedDataPath build && airlean check -- ./build/Build/Products/Debug/<YourApp>",
         "Swift / Xcode")
    | "cmake" =>
      if ptype == .llama_cpp then
        ("./build/bin/test-backend-ops", "airlean check -- ./build/bin/test-backend-ops", "CMake / C++ (llama.cpp)")
      else ("./build/test", "airlean check -- ./build/test", "CMake / C++")
    | "metal" =>
      ("./run_kernels", s!"airlean kernel {metalFiles.headD "shaders.metal"} --list-kernels", "Metal shaders")
    | _ => ("./run_tests", "airlean doctor", "Generic")
  { projectType := ptype, kind, frameworks, metalFiles, suggestedCommand, nextCommand, label }

def detectProject (inp : ProjectInput) : ProjectType := (detectProjectInfo inp).projectType

def defaultInfoForType : ProjectType → ProjectInfo
  | .mlx => detectProjectInfo { dependencies := ["mlx"], hasPytest := true }
  | .pytorch => detectProjectInfo { dependencies := ["torch"], hasPytest := true }
  | .llama_cpp => detectProjectInfo { files := ["ggml-metal.metal"] }
  | .metal_standalone => detectProjectInfo { files := ["shaders.metal"] }
  | .generic => detectProjectInfo {}

/-! ## `.airlean.toml` and GitHub Actions CI YAML rendering -/

def renderAirleanToml (info : ProjectInfo) : String :=
  let header :=
    "# AIRLean configuration (generated by `airlean init`; docs/usage.md#configuration).\n" ++
    s!"# Detected project: {info.label}\nfail-on = \"confirmed,definite\"\n"
  let checkBlock :=
    if info.kind == "python" || info.kind == "generic" then "\n[check]\n# quick = true\n# timeout = 300\n" else ""
  let kernelBlock :=
    if info.kind == "swift" || info.kind == "cmake" || info.kind == "metal" || !info.metalFiles.isEmpty then
      "\n[kernel]\nthreadgroups = \"all\"\n" ++
        (if info.kind == "metal" || !info.metalFiles.isEmpty then "watch-interval = 0.5\n" else "")
    else ""
  header ++ checkBlock ++ kernelBlock

private def ciBuildHint (info : ProjectInfo) : String :=
  match info.kind with
  | "cmake" =>
    "      # Build your CMake target before running AIRLean, e.g.:\n      # - run: cmake -B build && cmake --build build\n\n"
  | "swift" =>
    if info.suggestedCommand.startsWith ".build/" then
      "      # Build your Swift target first (avoid SIP-protected `/usr/bin/swift`; see docs/xcode.md):\n      # - run: swift build\n\n"
    else
      "      # Build your Xcode product first (avoid SIP-protected `/usr/bin/xcodebuild`; see docs/xcode.md):\n      # - run: xcodebuild build-for-testing -derivedDataPath build CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO\n\n"
  | "metal" => "      # Replace `command` with the test harness that dispatches your Metal shaders.\n\n"
  | "python" => "      # Install your project dependencies before running AIRLean.\n\n"
  | _ => ""

def renderCiYaml (info : ProjectInfo) : String :=
  "name: AIRLean Metal GPU Check\n\non:\n  push:\n    branches: [main]\n  pull_request:\n\n" ++
  "permissions:\n  contents: read\n  security-events: write\n\n" ++
  "jobs:\n  airlean:\n    runs-on: macos-26\n    steps:\n      - uses: actions/checkout@v7\n\n" ++
  ciBuildHint info ++
  s!"      - name: Run AIRLean\n        uses: qwopqwop200/AIRLean@v1\n        with:\n          command: \"{info.suggestedCommand}\"\n" ++
  "          fail-on: \"confirmed,definite\"\n          upload-sarif: \"true\"\n          python-version: \"3.12\"\n"

/-! ## Headline Theorems -/

private theorem append_ne_empty_of_left {a b : String} (ha : a.length > 0) : a ++ b ≠ "" := by
  intro h; have hlen : (a ++ b).length = 0 := by rw [h]; rfl
  rw [String.length_append] at hlen; omega

theorem detectProject_deterministic (a b : ProjectInput) (h : a = b) :
    detectProject a = detectProject b := congrArg detectProject h

theorem renderAirleanToml_nonempty (info : ProjectInfo) : renderAirleanToml info ≠ "" := by
  unfold renderAirleanToml; apply append_ne_empty_of_left
  simp only [String.length_append]; have : ("# AIRLean configuration (generated by `airlean init`; docs/usage.md#configuration).\n").length > 0 := by decide
  omega

theorem renderCiYaml_nonempty (info : ProjectInfo) : renderCiYaml info ≠ "" := by
  unfold renderCiYaml; apply append_ne_empty_of_left
  simp only [String.length_append]; have : ("name: AIRLean Metal GPU Check\n\non:\n  push:\n    branches: [main]\n  pull_request:\n\n").length > 0 := by decide
  omega

end AIRLean.Engine.InitGen
