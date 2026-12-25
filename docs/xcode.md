# Xcode & SwiftPM Integration

AIRLean's `--format xcode` output emits single-line diagnostics in the format Xcode's Issue Navigator parses:

```text
/abs/path/to/file.metal:line:col: error|warning: [AIRLean <TIER> <kind>] [in <kernel>] [(<context>)][: <message>]
<airlean>:1:1: warning: [AIRLean NOTE] <untrustworthy-run note>
```

(The `: ` separator is omitted if either the prefix or `<message>` is empty.)

- **Severity**: `CONFIRMED` and `DEFINITE` findings emit `error`; `SUSPECT` findings and run notes (`<airlean>:1:1: warning: [AIRLean NOTE] ...`) emit `warning`. Suppressed findings are omitted.
- **Paths & columns**: relative paths are resolved against the document's `cwd` (or the current working directory) to absolute paths so clicking an issue in Xcode jumps directly to the `.metal` line. Missing columns and lines default to `1`. Location resolution parses `src` (`file:line[:col]`, ignoring synthetic `<...>` paths) and otherwise falls back to `<kernel>:1:1:` (with `:` replaced by `_`) or `<airlean>:1:1:` (preserving `src` or `AIR line <line>` in the diagnostic context when present) so no finding is silently dropped.
- **Commands**: `--format xcode` (stdout) and `--format xcode:FILE` work with `airlean check`, `airlean analyze`, `airlean kernel`, and `airlean report` ([Output formats](usage.md#output-formats)).

> **Note on Xcode's stripped environment**: Xcode runs build phases and scheme scripts with a minimal `PATH` that excludes Homebrew, `uv`, and project virtualenvs, and `/usr/bin/python3` cannot be recorded. In Run Script phases and scheme actions, either invoke `.venv/bin/airlean` by absolute path or prepend your toolchain directory to `PATH` (for example `export PATH="/opt/homebrew/bin:$HOME/.local/bin:$PATH"`).

## 1. `xcodebuild` tests (`airlean record` + `airlean analyze --format xcode`)

Because `/usr/bin/xcodebuild` is SIP-protected, build the test products first (with ad-hoc signing and Hardened Runtime disabled for local testing), then record the test host / `xctest` run with `airlean record` and analyse with `--format xcode`:

```bash
# 1) Build the macOS test bundle without Hardened Runtime
xcodebuild build-for-testing \
  -scheme MyMetalApp \
  -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode \
  CODE_SIGN_IDENTITY='-' \
  ENABLE_HARDENED_RUNTIME=NO

# 2) Record the compiled test bundle (or pass --resign-copy for a signed .app)
XCTEST="$(xcrun --find xctest)"
TEST_BUNDLE="out/build/xcode/Build/Products/Debug/MyMetalAppTests.xctest"
airlean record out/recordings/xcode-tests.jsonl -- "$XCTEST" "$TEST_BUNDLE"

# 3) Analyse and emit Xcode Issue Navigator diagnostics
airlean analyze out/recordings/xcode-tests.jsonl --format xcode
```

To drive tests via `xcodebuild test-without-building` instead (for example when a test target requires an app host), run `airlean env --out out/recordings/xcode-tests.jsonl` (using a concrete writable `--out` path rather than an unset `$TEMP_DIR`), copy the raw `KEY`/`VALUE` pairs from its shell `export` lines (dropping `export`, surrounding quotes, and shell expansion suffixes such as `${PYTHONPATH:+:$PYTHONPATH}`) into the scheme's **Test → Arguments → Environment Variables** (see [Native project recipes](custom-kernels.md#native-project-recipes)), run `xcodebuild test-without-building ...`, and then run `airlean analyze out/recordings/xcode-tests.jsonl --format xcode`.

You can also convert any previously saved findings JSON into Xcode diagnostics at any time:

```bash
airlean report findings.json --format xcode
```

## 2. Swift Package Manager (`swift test`)

Because `/usr/bin/swift` is SIP-protected, build the SwiftPM test bundle with `swift build --build-tests`, then record `xctest` directly (do not pass `--resign-copy` to `xctest`, which is already ad-hoc signed without Hardened Runtime):

```bash
# 1) Build the package and its XCTest bundle
swift build --build-tests --package-path /path/to/MyMetalPkg

# 2) Record the test execution
XCTEST="$(xcrun --find xctest)"
airlean record out/recordings/swift-tests.jsonl -- \
  "$XCTEST" /path/to/MyMetalPkg/.build/debug/MyMetalPkgPackageTests.xctest

# 3) Analyse and emit Xcode-parseable diagnostics
airlean analyze out/recordings/swift-tests.jsonl --format xcode
```

For a single command that records, analyses, and prints Xcode diagnostics in one step:

```bash
airlean check --format xcode -- \
  "$(xcrun --find xctest)" /path/to/MyMetalPkg/.build/debug/MyMetalPkgPackageTests.xctest
```

Runnable SwiftPM and native templates live in [examples/native/](../examples/native/).

## 3. Xcode Run Script Build Phase & Scheme Post-action

### Run Script Build Phase (`.metallib` / `.metal` check)

Add a **Run Script** build phase after **Compile Metal Sources** (uncheck *Based on dependency analysis* or list your `.metallib` and launch spec as input files). Point directly to your non-system virtualenv's `airlean` binary so Xcode's stripped `PATH` does not pick up `/usr/bin/python3`:

```bash
#!/usr/bin/env bash
set -euo pipefail

# Xcode's build environment strips Homebrew/uv/venv from PATH.
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib"
SPEC="${SRCROOT}/shaders/launch.json"

if [ ! -x "$AIRLEAN" ]; then
  echo "${SRCROOT}/shaders/launch.json:1:1: warning: [AIRLean] ${AIRLEAN} not found; skipping Metal check"
  exit 0
fi

# --format xcode prints single-line diagnostics to stdout (parsed by Xcode Issue Navigator);
# progress and status lines go to stderr. With --no-gpu, exit 1 fails the build on DEFINITE bugs
# (CONFIRMED findings require GPU validation without --no-gpu).
"$AIRLEAN" kernel "$METALLIB" --spec "$SPEC" --no-gpu --format xcode
```

A reusable wrapper script is also available at [examples/native/xcode_build_phase.sh](../examples/native/xcode_build_phase.sh) (note that unlike the inline snippet's soft exit-0 warning above, `xcode_build_phase.sh` fails hard if `$AIRLEAN` is missing):

```bash
export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean" \
AIRLEAN_SPEC="${SRCROOT}/shaders/launch.json" \
METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib" \
  bash "${SRCROOT}/path/to/xcode_build_phase.sh"
```

### Scheme Test Post-action

When recording during Xcode's **Test** action, run `airlean env --out /path/to/airlean.jsonl` with a concrete writable path (rather than an unset `$TEMP_DIR`) and copy the raw `KEY`/`VALUE` pairs from its shell `export` lines (dropping `export`, quotes, and shell suffixes such as `${PYTHONPATH:+:$PYTHONPATH}`) into **Scheme → Test → Arguments → Environment Variables** (matching `REC` below), then add a **Scheme → Test → Post-actions** Run Script (with *Provide build settings from* set to your target):

```bash
#!/usr/bin/env bash
set -euo pipefail

export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
AIRLEAN="${SRCROOT}/.venv/bin/airlean"
REC="${TEMP_DIR}/airlean.jsonl"

if [ -f "$REC" ] && [ -x "$AIRLEAN" ]; then
  "$AIRLEAN" analyze "$REC" --format xcode --format "html:${TEMP_DIR}/airlean-report.html"
fi
```

See [docs/findings.md](findings.md) for what each finding tier (`CONFIRMED`, `DEFINITE`, `SUSPECT`) means.
