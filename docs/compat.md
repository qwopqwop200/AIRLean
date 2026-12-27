# Compatibility

AIRLean classifies platforms into three support tiers:

- `tested`: the test suite and benchmark run on this build, and the MEASURED rules of
  [apple-gpu.md](apple-gpu.md) were measured there.
- `expected`: should run, but the suite has not been validated there; verdicts resting on MEASURED
  hardware rules stay capped at `SUSPECT`.
- `unsupported`: does not run, or AIRLean refuses.

Only `main` and the latest `1.x` release are supported ([Support windows](#support-windows)).

## Chips and macOS

| Tier | Builds | Notes |
|---|---|---|
| tested | Builds with a committed profile in `lean/profiles/*.json` (table below) | Synced into `lean/AIRLean/Verdict/HwProfiles.lean` and this page by `scripts/sync_hw_profiles.py` (checked by `airlean doctor`, `verdictcheck`, and `scripts/preflight.sh`) |
| expected | Other Apple Silicon families (M3, unprofiled M1/M2/M4/M5/M6 variants) and other macOS builds | Undefined behaviour and bit-exact GPU agreement are unvalidated there ([apple-gpu.md](apple-gpu.md#10-open-questions)). `verdictcheck` `hwGate` caps unverified MEASURED rules at `SUSPECT`; specification-only rules stay `DEFINITE`/`CONFIRMED` |
| unsupported | Intel Macs, non-Apple GPUs, Linux, hosted macOS CI runners with paravirtual Metal (use `--no-gpu`) | `airlean doctor` fails the GPU check when no Apple GPU family Metal device is present |

### Tested hardware profiles

<!-- hw-profiles:start -->
| Chip | GPU family | macOS (build) | Metal toolchain | Coverage | Profile |
|---|---|---|---|---|---|
| Apple M5 Pro | Apple10 GPU family | macOS 27.3 (26C62) | 32023.928 | full (9/9 rules) + math tables | `lean/profiles/apple-m5-pro-macos-27.3-26c62.json` |
| Apple M5 Pro | Apple10 GPU family | macOS 27.3 (26C91) | 32023.928 | full (9/9 rules) + math tables | `lean/profiles/apple-m5-pro-macos-27.3-26c91.json` |
| Apple M6 | Apple11 GPU family | macOS 27.2 (26B123) | unknown | full (9/9 rules) + math tables | `lean/profiles/apple-m6-macos-27.2-26b123.json` |
| Apple M1 | Apple7 GPU family | macOS 26.7 (25G342) | unknown | partial (7/9 rules) + math tables | `lean/profiles/apple-m1-macos-26.7-25g342.json` |
| Apple M1 | Apple7 GPU family | macOS 27.2 (26B131) | unknown | partial (7/9 rules) + math tables | `lean/profiles/apple-m1-macos-27.2-26b131.json` |
| Apple M2 | Apple8 GPU family | macOS 26.7 (25G342) | unknown | partial (7/9 rules) + math tables | `lean/profiles/apple-m2-macos-26.7-25g342.json` |
| Apple M2 | Apple8 GPU family | macOS 27.2 (26B131) | unknown | partial (7/9 rules) + math tables | `lean/profiles/apple-m2-macos-27.2-26b131.json` |
| Apple M4 Pro | Apple9 GPU family | macOS 27.2 (26B123) | 32023.922 | full (9/9 rules) + math tables | `lean/profiles/apple-m4-pro-macos-27.2-26b123.json` |
<!-- hw-profiles:end -->

### Adding a new Apple Silicon chip or macOS build

To add a hardware profile for another Apple Silicon chip or macOS build:

```bash
# 1. Gather hardware probe and self-test data
airlean doctor --probes
airlean selftest --share

# 2. Add lean/profiles/<slug>.json matching docs/schema/hw-profile-v1.json
#    (omit any unverified rule so hwGate caps it at SUSPECT), then sync:
.venv/bin/python scripts/sync_hw_profiles.py

# 3. Rebuild Lean and verify audits, profile sync, and tests
(cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean)
.venv/bin/python scripts/sync_hw_profiles.py --check
.venv/bin/python -m pytest tests/test_airlean.py
```

`scripts/sync_hw_profiles.py` regenerates `lean/AIRLean/Verdict/HwProfiles.lean` and the table
above from `lean/profiles/*.json`. Partial profiles (for chips without Metal 4.1) unlock only
verified rules and keep the rest fail-closed at `SUSPECT`.

### Contributing hardware profiles and NAX layouts

Measurements from M3, M5, M6, or unprofiled M1/M2/M4 builds expand validated coverage while
keeping unverified rules fail-closed at `SUSPECT`:

1. Hardware rule profiles: run `airlean doctor --probes` and `airlean selftest --share`, then
   attach the output to a GitHub issue or open a PR with `lean/profiles/<slug>.json` (schema:
   [schema/hw-profile-v1.json](schema/hw-profile-v1.json)) synced via
   `scripts/sync_hw_profiles.py`.
2. NAX 16x16 `cooperative_tensor` and `convolution2d` layouts (Apple10/Apple11): follow
   [apple-gpu.md](apple-gpu.md#71-nax-apple10apple11-layout-probe-and-promotion-checklist).
   Apple M5 Pro (`Apple10`) sets `nax_coop_tensor_layout_verified: true` and
   `nax_conv2d_layout_verified: true` (backed by 16x16 `layoutNax`/`convLayoutNax` tables in
   `lean/AIRLean/Sem/Tensor.lean` for low-precision inputs and 8x8 when either input is `f32`,
   with unmeasured combinations kept `APPROX`). Apple M6 (`Apple11`) keeps both flags `false`
   until M6 hardware layouts are dumped. PyTorch 2.15+ also uses tensor ops on M4
   ([apple-gpu.md](apple-gpu.md#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)).

On untested builds, `airlean doctor` warns and `airlean check` prints one line:

```text
airlean: warning: Apple8 (Apple M2) on macOS 26.1 (25A100) is not a build AIRLean was tested on (Apple10 (Apple M5 Pro) on macOS 27.3 (26C62), ...); verdicts are not validated here (docs/compat.md)
```

Run `airlean doctor --probes` on untested builds to check that planted GPU-validation OOB,
ordering-race, and Stage B OOB canaries fire while an in-bounds control stays clean.

## Toolchain and Python

Xcode must provide the Metal toolchain (`metal`, `metal-as`, `metal-opt`, `metallib`; on Xcode 26+,
install via `xcodebuild -downloadComponent MetalToolchain`) and `clang` for `interpose.m` and
`metal_host.m`. Tested with toolchains `32023.922` and `32023.928` (Metal 4.1).

Source checkouts require `elan` matching `lean/lean-toolchain` (`4.34.1`, no Mathlib); `airlean
setup --lean` builds `airlean-bin`. The `py3-none-macosx_15_0_arm64` wheel bundles prebuilt
`airlean-bin`, `libleanshared.dylib`, Lean sources, and `cadical` (no `elan` needed). Sdists and
other wheels carry no Lean binaries and exit 4 on analysis.

| Runtime | Tested | Expected | Unsupported |
|---|---|---|---|
| AIRLean Python | 3.12; 3.11 and 3.13 in `scripts/preflight.sh` | `>= 3.11` (zero third-party runtime deps) | 3.10 and earlier |
| Recorded program Python | 3.12 | Any non-SIP CPython (`airlean/pyhook/` parses on 3.9+) | `/usr/bin/python3` and SIP-protected binaries (macOS strips `DYLD_INSERT_LIBRARIES`; use Homebrew, uv, or conda) |

Signal handling: `interpose.m` leaves `SIGINT` and `SIGHUP` untouched so interactive Ctrl-C works
normally. When left at `SIG_DFL` on entry, it installs flush-and-reraise handlers on `SIGABRT`,
`SIGSEGV`, `SIGBUS`, and `SIGTERM`, plus a libdispatch `SIGUSR1` handler for live `airlean rec
rotate` (disable with `MTLREC_ROTATE_SIGNAL=0`).

## Libraries

Any program dispatching Metal compute, render, or ray-tracing work runs under `airlean check --
<cmd>` or `airlean record`. Apple `/System/` frameworks (MPS, MPSGraph) are replayed on the GPU
but not AIR-interpreted unless `--apple-air` is passed, and their findings are capped at `SUSPECT`.

| Library | Tested | Expected / status |
|---|---|---|
| MLX | 0.32.4, 0.32.5, `main` at `b38ebf4` | Other releases (AIR read from shipped `.metallib`) |
| PyTorch (MPS) | 2.9.1, 2.15.0, nightly `2.17.0.dev20261209` | Other releases |
| llama.cpp / ggml | tag `b13115` | Other tags (`test-backend-ops`, `llama-completion`, `llama-server`) |
| candle (Metal) | 0.11.1 (`candle#3863`/`3852`/`4033`) | Rust Metal test binaries |
| tinygrad | 0.14.0 (`tinygrad#18701`) | Other releases (runtime-compiled source) |
| ExecuTorch (Metal) | experimental | `run_metal_test.sh` and runtime-compiled AOTInductor shaders |
| `stable-diffusion.cpp` | experimental | `sd-cli` and ggml diffusion `ops` binaries |
| Ollama (`mlxrunner`) | experimental | Source-built `mlxrunner` / Go tests (`--resign-copy` for hardened builds) |
| OpenMM (`openmm-metal`) | experimental | Python MD workloads or `TestMetal*` C++ binaries |
| CubeCL / Burn / MNN | experimental | `cargo test --features metal` and `-DMNN_METAL=ON` binaries |
| Core AI / `mlx-swift` / `mlx-vlm` / `mlx-audio` | experimental | Custom `.metal`/`.metallib`, SwiftPM, and multimodal workloads |
| WebGPU / Slang / MoltenVK | experimental | `wgpu`/Naga, Dawn/Tint, `slangc -target metal`, and SPIRV-Cross Metal pipelines |

## Support windows

| Dependency | Support window | Policy |
|---|---|---|
| Python | Active CPython `>=3.11` | Minor versions are dropped no earlier than upstream security EOL |
| macOS | Wheel targets macOS 15+ (`macosx_15_0_arm64`); best-effort on current and previous major releases on Apple Silicon | Only builds with profiles in `lean/profiles/*.json` validate MEASURED rules; unverified rules and builds cap MEASURED rules at `SUSPECT` |
| Xcode / Metal toolchain | Current and previous major Xcode releases | Tested with Metal toolchains `32023.922` and `32023.928` (Metal 4.1) |
| AIRLean releases | `main` and latest `1.x` release | Security fixes and false-positive demotions ship on `main` and latest `1.x` |

## Offline operation and telemetry

AIRLean runs offline by default and collects no telemetry:

- All analysis, recording, verification, and utility commands (`check`, `record`, `analyze`,
  `kernel`, `prove`, `verify`, `verify-opt`, `metallib-audit`, `hw-litmus`, `verify-det`,
  `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`, `diff`, `merge`, `stream`,
  `osv`, `diagnose`, `explain`, `report`, `doctor`, `demo`, `selftest`, `rec`, `perf`,
  `nan-origin`, `env`, `clean`, `completion`, `init`, `setup` without `--mlx-air`) make zero
  network calls.
- Recordings, caches, and findings stay local under `out/` (or `~/.cache/airlean` / `$AIRLEAN_OUT`).
- Network access happens only when explicitly fetching external tools or sources (`airlean setup
  --mlx-air`, `xcodebuild -downloadComponent MetalToolchain`, or `pip`/`uv` install).

## Stability

AIRLean uses `MAJOR.MINOR.PATCH` versioning. From `1.0.0`, the contracts below are pinned by
`tests/api-v1.json`, `docs/schema/`, and `tests/test_airlean.py`. Minor releases may add to them;
breaking changes require a new major version (except narrow soundness fixes noted below). Patch
releases fix bugs and false-positive demotions without adding contract surface.

| Contract | Version | Specification | Frozen artifact / test |
|---|---|---|---|
| CLI commands and flags (`airlean --help`) | package version | [usage.md](usage.md) | `cli` section of `tests/api-v1.json`, `tests/test_airlean.py` |
| pytest plugin options (`--airlean*`) | package version | [usage.md](usage.md#pytest-plugin) | `pytest` section of `tests/api-v1.json`, `tests/test_airlean.py` |
| Exit codes 0-4 and precedence | package version | [usage.md](usage.md#exit-codes) | `tests/test_airlean.py` |
| Findings document (`--json`) | `schema_version` 1 | [schema/findings-v1.json](schema/findings-v1.json), [analyses.md](analyses.md) | `docs/schema/findings-v1.json`, `tests/test_airlean.py` |
| Auxiliary JSON outputs (`doctor`, `explain`, `diff`, `stream`, `osv`, `diagnostics`, `hw-profile`, `kernel-spec`, `prove`) | `schema_version` 1 (`osv` 1.6.0) | `docs/schema/*-v1.json` | `docs/schema/*-v1.json`, `tests/test_airlean.py` |
| Recording format | `format_version` 2.5 (reads all older 1.x/2.x and legacy v0) | [architecture.md](architecture.md) | [schema/recording-v2.json](schema/recording-v2.json), `airlean-test native-suite` |
| Python API (`airlean.__all__`) | package version | [usage.md](usage.md) | `python` section of `tests/api-v1.json`, `tests/test_airlean.py` |
| Recorder C exports (`mtlrec_*`) | package version | [usage.md](usage.md#the-recorders-exported-functions) | `c` section of `tests/api-v1.json`, `tests/test_airlean.py` |

Outputs without a schema in `docs/schema/` (`airlean perf`, `kernel --batch` summaries, witness
certificates, `rec pack` manifests) are provisional in `1.x`.

### Compatible and breaking changes

Compatible minor-release additions include new commands, flags, flag list values, finding kinds,
`details`/`stats`/coverage keys (readers must ignore unknown keys and kinds), minor recording
format fields or events, Python exports, keyword arguments with defaults, and dataclass fields
with defaults.

Breaking changes (major version only, after deprecation) include removing or renaming any
contracted name, flag, key, or exit code; changing types, defaults, parameter order, or exit-code
precedence; adding a tier or enum value to a closed schema list; bumping major recording format
version; or adding a `requires` feature (allowed in a minor release only for a soundness fix,
documented in release notes).

### Deprecation and non-contract surfaces

Deprecated flags warn on stderr, deprecated Python names emit `DeprecationWarning`, and
deprecated JSON keys stay written with `"deprecated"` in schema descriptions for at least one
minor release before removal in the next major version. Recordings (format `<= 2.5`) stay readable
across `1.x` and future major versions; AIRLean never rewrites recordings in place and exits 4 on
an unknown major version or `requires` feature.

Not part of the stability contract: verdicts (patch releases may detect new bugs or demote false
positives), human-readable text output (parse `--json`), internal `airlean-bin` stdin/stdout JSON
protocols, tuning limits (timeouts, worker counts, byte caps, sampling), and recorder environment
variables.

Preview checkers listed in [analyses.md](analyses.md#preview-gate) stay capped at `SUSPECT`
(or their pre-promotion tier via `previewCap` in `lean/AIRLean/Verdict/Guards.lean`) unless
`--preview` is passed.
