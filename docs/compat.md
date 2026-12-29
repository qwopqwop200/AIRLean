# Compatibility

AIRLean classifies platforms into three tiers. `tested` means the test suite passes and MEASURED rules of
[apple-gpu.md](apple-gpu.md) are validated. `expected` means AIRLean runs, but MEASURED hardware rules cap at
`SUSPECT`. `unsupported` means it does not run or AIRLean refuses. Only `main` and the latest `2.x`
release are supported ([Support windows](#support-windows)).

## Additions in v2.1.0

`2.1.0` adds spec-based render pass and render-to-compute hazard checks (`hazard-render`), fragment
quad-uniformity checks (`quad-derivative-after-discard`, `quad-derivative-divergent`), mesh shader
output bounds and primitive-count race checks (`mesh-output-oob`, `mesh-prim-count-race`),
standalone `airlean kernel` ping-pong texture race checks (`race-texture`), and ray-tracing pipeline
hazard checks (`hazard-rt`). All additions are 100% backward compatible with `2.x` CLI flags,
JSON schemas, recordings, Python exports, and C exports.

## Breaking changes in v2.0.0

v2.0.0 removed standalone v1.x specification, trace, and JSON-RPC checkers to focus only on
the core Metal GPU bug-finding pipeline (recording, GPU replay, compiled AIR evaluation, Stage C
symbolic search, Stage D differential execution, inter-dispatch hazards, 32-bit address overflow,
`.metallib` audit, and differential fuzzing):

| Area | v2.0.0 change |
|---|---|
| Removed CLI commands | `prove` (`proveCheck`), `verify-opt`, `verify-receipt`, `wavecheck` (Wave 1-9 checkers), `osv` (`osv check`, `osv export`), `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, and `check-batch-invariant`. |
| Removed Lean modules and assumptions | Removed 104 standalone `lean/AIRLean/Prove/*` specification-prover modules (the 6 `FastDivmod*`, `Prune*`, and `PrecisionGate*` helpers used by `Symb/` and `Verdict/` remain), Wave 1-9 standalone modules, `Cmd/ProveCheck.lean`, `Cmd/WaveCheck.lean`, `A-IDEAL-REAL`, `A-PROVE-DISJOINT-BUFS`, and `A-OPAQUE-POINTWISE`. That leaves `22` canonical assumptions in `Verdict/Assumptions.lean`. |
| Removed examples & CLI flags | `docs/examples/add.metal`, `docs/examples/add.spec`, and flags dropped from `CliArgs.lean` (including `--mlx-air`, `--older-than`, `--batch`, `--watch`, and `--conformance`). |
| Updated stability & CI policy | Package version is `2.0.0` (stability policy updated to `2.x` below). Hosted CI runners use `ubuntu-latest` and `macos-26`. |

## Chips and macOS

| Tier | Builds | Notes |
|---|---|---|
| tested | Committed profiles in `lean/profiles/*.json` (table below) | Synced into `lean/AIRLean/Verdict/HwProfiles.lean` and this page via `scripts/sync_hw_profiles.py` |
| expected | Other Apple Silicon (M3, unprofiled M1/M2/M4/M5/M6 builds) | `verdictcheck` `hwGate` caps unverified MEASURED rules at `SUSPECT`. Spec-only rules stay `DEFINITE`/`CONFIRMED` |
| unsupported | Intel Macs, non-Apple GPUs, Linux, hosted macOS CI runners with paravirtual Metal (use `--no-gpu`) | `airlean doctor` fails the GPU check without an Apple GPU family Metal device |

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

```bash
airlean doctor --probes
airlean selftest
# Add lean/profiles/<slug>.json matching docs/schema/hw-profile-v1.json
# (omit unverified rules so hwGate caps them at SUSPECT), then sync and verify:
.venv/bin/python scripts/sync_hw_profiles.py
(cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean)
.venv/bin/python scripts/sync_hw_profiles.py --check
.venv/bin/python -m pytest tests/test_airlean.py
```

Partial profiles (chips without Metal 4.1) enable verified rules only and keep the rest fail-closed
at `SUSPECT`.

### Contributing hardware profiles and NAX layouts

1. For hardware profiles, run `airlean doctor --probes` and `airlean selftest`, then attach the
   output to an issue or open a PR with `lean/profiles/<slug>.json` ([schema/hw-profile-v1.json](schema/hw-profile-v1.json))
   synced via `scripts/sync_hw_profiles.py`.
2. For NAX 16x16 `cooperative_tensor` and `convolution2d` layouts (`Apple10`/`Apple11`), see
   [apple-gpu.md](apple-gpu.md). Apple M5 Pro (`Apple10`) sets `nax_coop_tensor_layout_verified`
   and `nax_conv2d_layout_verified` to `true`. In `lean/AIRLean/Sem/Tensor.lean`,
   `layoutNax`/`convLayoutNax` use 16x16 for low-precision inputs, 8x8 when either input is `f32`,
   and `APPROX` for unmeasured combinations. Apple M6 (`Apple11`) keeps both `false` until M6 hardware
   layouts are dumped. PyTorch 2.15+ also uses tensor ops on M4.

On untested builds, `airlean doctor` warns and `airlean check` prints one warning line naming the
unprofiled chip/build. Run `airlean doctor --probes` to check GPU-validation, ordering-race, and
Stage B OOB canaries against an in-bounds control.

## Toolchain and Python

Xcode must provide the Metal toolchain (`metal`, `metal-as`, `metal-opt`, `metallib`, and on Xcode 26+,
`xcodebuild -downloadComponent MetalToolchain`) and `clang` for `airlean/interpose/` and `metal_host.m`.
Tested with toolchains `32023.922` and `32023.928` (Metal 4.1). Source checkouts need `elan`
matching `lean/lean-toolchain` (`4.34.1`, no Mathlib). The `py3-none-macosx_15_0_arm64` wheel
bundles prebuilt `airlean-bin`, `libleanshared.dylib`, Lean sources, `cadical`, and `airlean-metal-host`. Sdists carry no
Lean binaries and exit `4` on analysis.

| Runtime | Tested | Expected | Unsupported |
|---|---|---|---|
| AIRLean Python | 3.12 (3.11 and 3.13 in `preflight.sh`) | `>= 3.11`, stdlib-only | `<= 3.10` |
| Recorded Python | 3.12 | Any non-SIP CPython (`pyhook/` parses on 3.9+) | `/usr/bin/python3` and SIP-protected binaries (macOS strips `DYLD_INSERT_LIBRARIES`) |

For signal handling, `airlean/interpose/` leaves `SIGINT` and `SIGHUP` untouched. When at `SIG_DFL` on entry,
it installs flush-and-reraise handlers on `SIGABRT`, `SIGSEGV`, `SIGBUS`, and `SIGTERM`, plus a
libdispatch `SIGUSR1` handler for live `airlean rec rotate` (disable with `MTLREC_ROTATE_SIGNAL=0`).

## Libraries

Any Metal compute, render, or raytracing program runs under `airlean check -- <cmd>` or `airlean
record`. Apple `/System/` frameworks (MPS, MPSGraph) replay on the GPU without AIR evaluation
unless `--apple-air` is set, and findings stay capped at `SUSPECT`.

| Library | Tested | Expected / notes |
|---|---|---|
| MLX | 0.32.4, 0.32.5, `main` at `b38ebf4` | Other releases (shipped `.metallib`) |
| PyTorch (MPS) | 2.9.1, 2.15.0, nightly `2.17.0.dev20261209` | Other releases |
| llama.cpp / ggml | tag `b13115` | Other tags (`test-backend-ops`, `llama-completion`, `llama-server`) |
| candle (Metal) | 0.11.1 (`candle#3863`/`3852`/`4033`) | Rust Metal test binaries |
| tinygrad | 0.14.0 (`tinygrad#18701`) | Other releases (runtime-compiled MSL) |
| ExecuTorch / `stable-diffusion.cpp` / Ollama / OpenMM / CubeCL / Burn / MNN | experimental | Custom Metal pipelines |
| Core AI / `mlx-swift` / `mlx-vlm` / `mlx-audio` / WebGPU (`wgpu`/Naga, Dawn/Tint) / Slang / MoltenVK | experimental | Custom `.metal`/`.metallib`, SwiftPM, and translated Metal pipelines |

## Support windows

| Dependency | Support window | Policy |
|---|---|---|
| Python | Active CPython `>= 3.11` | Minor versions dropped no earlier than upstream security EOL |
| macOS | macOS 15+ (`macosx_15_0_arm64`). Best-effort on current/previous major | Only committed `lean/profiles/*.json` validate MEASURED rules. Others cap at `SUSPECT` |
| Xcode / Metal toolchain | Current and previous major Xcode releases | Tested with `32023.922` and `32023.928` (Metal 4.1) |
| AIRLean releases | `main` and latest `2.x` | Security fixes and false-positive demotions ship on `main` and latest `2.x` |

## Offline operation and telemetry

AIRLean runs offline by default and collects zero telemetry:

- All analysis, recording, verification, and utility commands (`check`, `record`, `analyze`,
  `kernel`, `fuzz`, `verify`, `metallib-audit`, `diff`, `merge`, `stream`, `diagnose`, `explain`,
  `export`, `report`, `report-fp`, `lint-report`, `doctor`, `demo`, `selftest`, `rec`, `perf`,
  `nan-origin`, `env`, `clean`, `completion`, `init`, `setup`, `metal-info`) make zero network
  calls.
- Recordings, caches, and findings stay local under `out/`, `~/Library/Caches/airlean`, or
  `$AIRLEAN_OUT`.
- Network calls occur only when explicitly fetching external tools (`xcodebuild
  -downloadComponent MetalToolchain` or `brew`/`pip`/`uv` install).

## Stability

AIRLean follows `MAJOR.MINOR.PATCH` versioning. In `2.x`, these contracts are pinned by
`tests/api-v1.json`, `docs/schema/`, and `tests/test_airlean.py`.

| Contract | Version | Specification | Pinned by |
|---|---|---|---|
| CLI commands, flags, pytest plugin (`--airlean*`), exit codes `0`-`4` | package version (`2.1.0`) | [usage.md](usage.md), [usage.md#exit-codes](usage.md#exit-codes) | `tests/api-v1.json`, `tests/test_airlean.py` |
| Findings JSON (`--json`) | `schema_version` 1 | [schema/findings-v1.json](schema/findings-v1.json), [analyses.md](analyses.md) | `docs/schema/findings-v1.json`, `tests/test_airlean.py` |
| Active auxiliary JSON (`doctor`, `explain`, `diff`, `stream`, `diagnostics`) | `schema_version` 1 (v2.1.0 CLI shapes) | `docs/schema/*-v1.json` | `docs/schema/*-v1.json`, `tests/test_airlean.py` |
| Hardware profiles (`lean/profiles/*.json`) | `schema_version` 1 | [schema/hw-profile-v1.json](schema/hw-profile-v1.json) | `scripts/sync_hw_profiles.py --check` |
| Recording format | `format_version` 2.5 (reads `0`, `1.x`, `2.x`) | [architecture.md](architecture.md) | [schema/recording-v2.json](schema/recording-v2.json), `native-suite` |
| Python API (`airlean.__all__`) & C exports (`mtlrec_*`) | package version (`2.1.0`) | [usage.md](usage.md) | `tests/api-v1.json`, `tests/test_airlean.py` |

Outputs without a schema (`airlean perf`, witness certificates, `rec pack` manifests) are
provisional in `2.x`. Historical v1.x schema files (`osv-v1.json`, `prove-v1.json`,
`kernel-spec-v1.json`) remain in `docs/schema/` only as archived artifacts of removed v1.x commands.
Minor releases may add commands, flags, finding kinds, `details`/coverage keys (ignore unknown
keys), recording fields/events, Python exports, and defaulted kwargs/fields. Breaking changes
require a major release after at least one minor release of deprecation warnings. Recordings
(`<= 2.5`) stay readable across major versions. Unknown major versions or `requires` features exit
`4`.

Non-contract surfaces include verdicts (patch releases may catch new bugs or demote false positives),
human-readable text output (parse `--json`), internal `airlean-bin` JSON IPC, tuning limits, and
recorder env vars. Preview checkers ([analyses.md](analyses.md)) stay capped at `SUSPECT` via
`previewCap` in `Verdict/Guards.lean` unless `--preview` is passed.
