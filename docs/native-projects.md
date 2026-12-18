# Native project recipes

AIRLean records any non-SIP macOS process that dispatches Metal compute work. Native build
drivers such as `/usr/bin/swift` and `/usr/bin/xcodebuild` are SIP-protected, so macOS strips
`DYLD_INSERT_LIBRARIES` from them; build first and record the compiled test binary or pass the
recorder environment to the test process.

Runnable examples live under [examples/native/](../examples/native/).

## 1. CMake and `ctest` (with `.metallib` build phase)

See [examples/native/cmake_metal/](../examples/native/cmake_metal/).

Build the `.metallib` and C++/Objective-C++ test target with CMake, then either run the test
binary directly under `airlean check` or run `ctest` with `airlean env` (Homebrew `ctest` is
non-SIP, so child test processes inherit `DYLD_INSERT_LIBRARIES`):

```bash
cmake -S examples/native/cmake_metal -B out/build/cmake_metal
cmake --build out/build/cmake_metal

# Single test binary:
airlean check -- out/build/cmake_metal/metal_test

# Entire ctest suite into one recording:
(
  eval "$(airlean env --out out/recordings/ctest.jsonl)"
  ctest --test-dir out/build/cmake_metal --output-on-failure
)
airlean analyze out/recordings/ctest.jsonl
```

## 2. Swift Package Manager (`swift test` / `swift build`)

See [examples/native/swift_metal/](../examples/native/swift_metal/).

`/usr/bin/swift` is SIP-protected, so build first and invoke the compiled executable or
`xctest` test bundle directly:

```bash
# Executable target:
swift build --package-path examples/native/swift_metal
airlean check -- examples/native/swift_metal/.build/debug/MetalCheck

# Test target (`swift test` builds the .xctest bundle under .build/debug/):
swift build --build-tests --package-path /path/to/pkg
XCTEST="$(xcrun --find xctest)"
airlean check --resign-copy -- "$XCTEST" /path/to/pkg/.build/debug/MyPkgPackageTests.xctest
```

## 3. Xcode (`xcodebuild build-for-testing`)

Build for testing with ad-hoc signing and hardened runtime disabled (or use `--resign-copy` on
the built app/test runner):

```bash
xcodebuild build-for-testing \
  -scheme MyMetalApp \
  -destination 'platform=macOS' \
  -derivedDataPath out/build/xcode \
  CODE_SIGN_IDENTITY='-' \
  ENABLE_HARDENED_RUNTIME=NO

# Record the built app binary directly (or pass the .app bundle with --resign-copy):
airlean check --resign-copy -- out/build/xcode/Build/Products/Debug/MyMetalApp.app
```

To run inside Xcode's own Test action without leaving the IDE, print the recorder variables with
`airlean env --out /tmp/xcode-metal.jsonl` and add every `export`ed variable it prints
(`DYLD_INSERT_LIBRARIES`, `MTLREC_OUT`, `MTLREC_SNAPSHOT`, `MTLREC_EVENTS`, `MTLREC_MAX_BYTES`,
`MTLREC_AFTER`, `MTLREC_LIBDIR`) to your Scheme's **Test → Arguments → Environment Variables**
(with **Disable Library Validation** or ad-hoc signing enabled), then run
`airlean analyze /tmp/xcode-metal.jsonl`.

## 4. Rust (`cargo test`)

See [examples/native/cargo_metal/](../examples/native/cargo_metal/) and `airlean.targets.candle`.

Build test executables without running them, then record each compiled binary directly (add
`--features metal` for crates such as `candle` that gate Metal behind a Cargo feature):

```bash
BINS=$(cargo test --no-run --message-format=json \
  | python3 -c 'import json,sys; print("\n".join(m["executable"] for l in sys.stdin if l.startswith("{") for m in [json.loads(l)] if m.get("reason")=="compiler-artifact" and m.get("executable")))')

for bin in $BINS; do
  airlean check -- "$bin" --nocapture
done
```

## 5. `.metallib` build-phase integration

See [examples/native/xcode_build_phase.sh](../examples/native/xcode_build_phase.sh).

You can check a compiled `.metallib` at build time—without running the host application—by
pairing it with a JSON launch-spec file (`airlean kernel --spec`):

```bash
xcrun -sdk macosx metal -c kernel.metal -o kernel.air
xcrun -sdk macosx metallib kernel.air -o default.metallib
airlean kernel default.metallib --kernel vec_add --grid 64 --threadgroup 32 \
  --buf a=64:float32:arange --buf b=64:float32:0 --no-gpu
```

In Xcode, add a **Run Script** build phase after **Compile Metal Sources** calling
`examples/native/xcode_build_phase.sh` (using `--no-gpu` for fast stage B checks during builds).
