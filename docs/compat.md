# Compatibility

What AIRLean runs on, in three tiers:

- **tested**: the test suite and the benchmark run there, and the MEASURED hardware facts of
  [apple-gpu.md](apple-gpu.md) were measured there;
- **expected**: should work, but nobody has run the suite there; verdicts are not validated;
- **unsupported**: does not work, or AIRLean refuses.

Only `main` and the latest `1.x` release are supported (see [Support windows](#support-windows)).

## Chips and macOS

| Tier | Builds | Notes |
|---|---|---|
| tested | Builds with a committed profile under `airlean/hw/profiles/*.json` (table below) | Single source of truth: loaded dynamically by `airlean.tools.doctor.TESTED` and `airlean.gpu.mathtab.KNOWN` (via `airlean.hw.registry`), and synced into `lean/AIRLean/Verdict/HwProfiles.lean` and this table via `scripts/sync_hw_profiles.py` |
| expected | other Apple-silicon GPU families (M3, unprofiled M1/M2/M4/M5/M6 variants) and other macOS versions or builds | undefined behaviour (out-of-bounds values, races, uninitialised memory) may look different there ([apple-gpu.md](apple-gpu.md) "Open questions"), and the evaluator's bit-exact agreement with the GPU was checked on the tested builds only. Findings resting on unverified MEASURED hardware rules (`verdictcheck` `hwGate`) are capped at SUSPECT; specification-only rules stay DEFINITE/CONFIRMED |
| unsupported | Intel Macs and other non-Apple GPUs, Linux, hosted macOS CI runners (paravirtual Metal device; unsupported for GPU replay — use `--no-gpu`) | `airlean doctor` fails the GPU check when there is no Metal device or it is not an Apple GPU family |

### Tested hardware profiles

<!-- hw-profiles:start -->
| Chip | GPU family | macOS (build) | Metal toolchain | Coverage | Profile |
|---|---|---|---|---|---|
| Apple M5 Pro | Apple10 GPU family | macOS 27.3 (26C62) | 32023.928 | full (9/9 rules) + math tables | `airlean/hw/profiles/apple-m5-pro-macos-27.3-26c62.json` |
| Apple M5 Pro | Apple10 GPU family | macOS 27.3 (26C91) | 32023.928 | full (9/9 rules) + math tables | `airlean/hw/profiles/apple-m5-pro-macos-27.3-26c91.json` |
| Apple M6 | Apple11 GPU family | macOS 27.2 (26B123) | unknown | full (9/9 rules) + math tables | `airlean/hw/profiles/apple-m6-macos-27.2-26b123.json` |
| Apple M1 | Apple7 GPU family | macOS 26.7 (25G342) | unknown | partial (7/9 rules) + math tables | `airlean/hw/profiles/apple-m1-macos-26.7-25g342.json` |
| Apple M1 | Apple7 GPU family | macOS 27.2 (26B131) | unknown | partial (7/9 rules) + math tables | `airlean/hw/profiles/apple-m1-macos-27.2-26b131.json` |
| Apple M2 | Apple8 GPU family | macOS 26.7 (25G342) | unknown | partial (7/9 rules) + math tables | `airlean/hw/profiles/apple-m2-macos-26.7-25g342.json` |
| Apple M2 | Apple8 GPU family | macOS 27.2 (26B131) | unknown | partial (7/9 rules) + math tables | `airlean/hw/profiles/apple-m2-macos-27.2-26b131.json` |
| Apple M4 Pro | Apple9 GPU family | macOS 27.2 (26B123) | 32023.922 | full (9/9 rules) + math tables | `airlean/hw/profiles/apple-m4-pro-macos-27.2-26b123.json` |
<!-- hw-profiles:end -->

### Adding a new Apple Silicon chip or macOS build

Any contributor with another Apple Silicon Mac (M1–M3, M4 Max/Ultra, M5/M6 variants, or a
newer/older macOS build) can add a profile in one PR without editing Lean or docs by hand:

```bash
# 1. Inspect your chip/macOS and measure hardware probes (or add --fast for a quick partial profile)
.venv/bin/python scripts/hw_profile.py --detect
.venv/bin/python scripts/hw_profile.py --write

# 2. Rebuild the Lean decider and verify the axiom audit & profile sync tests
cd lean && lake build && lake env lean AxiomAudit.lean && cd ..
.venv/bin/python scripts/sync_hw_profiles.py --check
.venv/bin/python -m pytest tests/cli/test_hw_profiles.py tests/cli/test_doctor.py
```

`scripts/hw_profile.py --write` runs isolated GPU probes, derives `verified_rules` /
`verified_sources` conservatively (any skipped or failing probe stays omitted so Lean's `hwGate`
keeps that rule safely capped at `SUSPECT`), writes `airlean/hw/profiles/<slug>.json` with no
machine-local paths, and runs `scripts/sync_hw_profiles.py` to regenerate
`lean/AIRLean/Verdict/HwProfiles.lean` and the table above. Partial profiles (e.g. from `--fast`
or chips without Metal 4.1) are supported: `hwGate` unlocks only the rules verified on
that build and keeps the rest at `SUSPECT`.

If you prefer not to open a PR, run `airlean doctor --probes` and `airlean selftest --share` and
open a **Hardware validation report** issue on GitHub.

### Contributing hardware profiles and NAX layouts

Community measurements from **Apple M3**, **Apple M5**, and **Apple M6** owners (as well as
unprofiled M1/M2/M4 variants or new macOS builds) help expand the validated hardware matrix while
keeping unverified rules fail-closed at `SUSPECT`:

1. **Hardware rule profiles (M3, M5, M6, or new macOS builds):**
   - From a wheel installation (runs `doctor --probes` and bundled examples) or a source checkout
     (where `airlean selftest --share` requires `mlx==0.32.4` in `.venv`), run:
     ```bash
     airlean doctor --probes
     airlean selftest --share
     ```
     Attach the resulting summary — or, in a source checkout, the stdout JSON from
     `scripts/hw_profile.py` (without `--write`, for a GitHub Issue) or the written
     `airlean/hw/profiles/<slug>.json` from `scripts/hw_profile.py --write` (for a PR) — so
     maintainers can verify and promote the chip profile under `airlean/hw/profiles/`.
2. **NAX 16×16 `cooperative_tensor` & `convolution2d` layouts (M5 / M6 Apple10+ NAX silicon):**
   - From a source checkout on Apple10 (`M5`) or Apple11 (`M6`) hardware, run the portable NAX
     measurement probe:
     ```bash
     .venv/bin/python eval/research/probes/tensor.py --nax --full-dump -o nax_probe.json
     ```
   - Attach `nax_probe.json` to a GitHub Issue or PR. Maintainers verify the 16×16 cooperative tile
     mappings and promote them into `airlean/hw/profiles/` and `lean/AIRLean/Sem/Tensor.lean`
     (leaving `nax_coop_tensor_layout_verified` and `nax_conv2d_layout_verified` at `false` until
     bit-exact agreement is confirmed).

On a build that is not tested, `airlean doctor` warns and `airlean check` prints one line:

```
airlean: warning: Apple8 (Apple M2) on macOS 26.1 (25A100) is not a build AIRLean was tested on (Apple10 (Apple M5 Pro) on macOS 27.3 (26C62), ...); verdicts are not validated here (docs/compat.md)
```

Run `airlean doctor --probes` there: the probes check that a planted GPU-validation out-of-bounds
write, an ordering-checker race, and a Stage B evaluator OOB kernel are reported, while an
in-bounds control kernel stays clean (plus a Metal 4.1 packed FP8 numeric sanity check in source
checkouts).

On M5/M6 (GPU generation 17+ and macOS 26.2 or later), MLX runs its tensor-op (`*_nax`) kernels;
the evaluator models `matmul2d`, `convolution2d`, slices, and element pointers (graduated out of
`--preview`, with unmeasured layouts/non-exact types kept `SUSPECT` or reported as not analysed).
Apple M5 Pro (`Apple10`) now has `nax_coop_tensor_layout_verified: true` and
`nax_conv2d_layout_verified: true` backed by full 16×16 NAX layout tables (`layoutNax` and
`convLayoutNax` in `lean/AIRLean/Sem/Tensor.lean`, measured 27/27 + 13/13 `matmul2d`, 10/10
cooperative inputs `op=0,1`, 6/6 Metal 4.1 FP8/FP4, and 10/10 + 9/9 `convolution2d` bit-exact on
Apple M5 Pro `26C91`, using 16×16 NAX for low-precision inputs and 8×8 whenever either input is
`f32`, with unmeasured combinations kept fail-closed `APPROX`). Apple M6 (`Apple11`) keeps both NAX
layout verification flags `false` until M6 hardware is dumped. To measure NAX layouts on M5/M6
hardware, run:

```bash
.venv/bin/python eval/research/probes/tensor.py --nax -o /tmp/nax_tensor_probe.json
```

See [apple-gpu.md](apple-gpu.md#71-nax-apple10apple11-layout-probe-and-promotion-checklist) for
the expected JSON format and promotion checklist. PyTorch 2.15 and later uses tensor ops on M4
too ([apple-gpu.md](apple-gpu.md#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)).

## Toolchain

Xcode with the Metal toolchain (`metal`, `metal-as`, `metal-opt`, `metallib`); Xcode 26 and
later ship it separately (`xcodebuild -downloadComponent MetalToolchain`). Tested with Metal
toolchains 32023.922 and 32023.928 (Metal 4.1). The recorder is built on first use with `clang`
from the command line tools. `airlean doctor` checks both.

Lean decides every verdict. In a source checkout that needs elan with the toolchain in
`lean/lean-toolchain` (Lean 4.34.1, no Mathlib): `airlean setup --lean` builds the executables
and `airlean doctor` checks them. The macOS arm64 wheel (`py3-none-macosx_15_0_arm64`, built on
macOS 26 (`macos-26` runner, targeting macOS 15+) by `.github/workflows/release.yml`) carries them
prebuilt and needs no elan; other wheels and the sdist have none, and every analysis there stops
with exit 4.

## Python

| What | Tested | Expected | Unsupported |
|---|---|---|---|
| AIRLean's own Python | 3.12; 3.11 and 3.13 run the GPU-free suite (`scripts/preflight.sh`) | later versions (`requires-python = ">=3.11"`) | 3.10 and earlier |
| The recorded program's Python | 3.12 (the benchmark venvs) | any CPython the recorder can be injected into; the hook files in `airlean/record/pyhook/` parse on 3.9 (not imported there) | `/usr/bin/python3` and other binaries protected by System Integrity Protection: the dynamic loader ignores `DYLD_INSERT_LIBRARIES` for them; use a Python from Homebrew, uv or conda |

The recorder leaves `SIGINT` and `SIGHUP` untouched so interactive Ctrl-C (`KeyboardInterrupt` and
`finally` blocks in Python) behaves identically under recording. When the recorded program leaves
them at `SIG_DFL` on entry, the recorder installs handlers on `SIGABRT`, `SIGSEGV`, `SIGBUS` (to
flush a `"crashed"` line before re-raising), `SIGTERM` (to flush an `"exit"` line when idle before
re-raising), and `SIGUSR1` (handled via libdispatch for live `airlean rec rotate`; disable with
`MTLREC_ROTATE_SIGNAL=0` if the target program uses `SIGUSR1`).

## Libraries

Tested means the benchmark (`airlean/dev/bench.py` `LIBVER`, [benchmark.md](benchmark.md)) runs
there.

| Library | Tested | Expected / status |
|---|---|---|
| MLX | 0.32.4, 0.32.5, main at `b38ebf4` | other releases (the AIR is read from the shipped metallib) |
| PyTorch (MPS) | 2.9.1, 2.15.0, nightly 2.17.0.dev20261209 | other releases |
| llama.cpp / ggml | tag `b13115` | other tags (`airlean.targets.ggml --tag`) |
| candle (Metal) | 0.11.1 (`airlean.targets.candle`, `candle#3863`/`3852`/`4033`) | Rust test binaries via `airlean.targets.candle` and fuzzer adapter `airlean.fuzz.candle_backend` |
| tinygrad | 0.14.0 (`airlean.targets.tinygrad`, `tinygrad#18701`) | other releases (recorded as run-time compiled source) |
| ExecuTorch (Metal) | — (experimental) | recorded via `airlean.targets.executorch` (ExecuTorch's `run_metal_test.sh`, under `tests/` or `backends/apple/metal/tests/`, runtime-compiled AOTInductor/Metal shaders) |
| stable-diffusion.cpp | — (experimental) | `sd-cli` or ggml diffusion `ops` workloads via `airlean.targets.sdcpp` |
| Ollama (`mlxrunner`) | — (experimental) | source-built `mlxrunner` / Go test binary via `airlean.targets.ollama_mlx` (with `--resign-copy` for hardened-runtime builds) |
| OpenMM (`openmm-metal`) | — (experimental) | Python MD workloads or `TestMetal*` C++ binaries via `airlean.targets.openmm` (atomics-focused non-ML target) |
| CubeCL / Burn (Metal) | — (experimental) | Rust test binaries via `airlean.targets.cubecl` (`cargo test --features metal`) |
| MNN (Metal) | — (experimental) | C++ `run_test.out` / `benchmark.out` binaries (`-DMNN_METAL=ON`) via `airlean.targets.mnn` |
| Core AI custom Metal kernels | — (experimental) | Custom `.metal`/`.metallib`/Core ML custom-layer harnesses via `airlean.targets.core_ai` (Apple framework dispatches remain capped at SUSPECT) |
| WebGPU (`wgpu`/Naga, Dawn/Tint) | — (experimental) | Rust/C++ WebGPU compute shaders lowered to Metal via `airlean.targets.webgpu` |
| `mlx-swift` | — (experimental) | Swift Package Manager test binaries via `airlean.targets.mlx_swift` |
| Slang (`slangc -target metal`) | — (experimental) | Slang shaders compiled to Metal via `airlean.targets.slang` |
| MoltenVK / SPIRV-Cross | — (experimental) | Vulkan compute pipelines lowered to Metal via `airlean.targets.moltenvk` |
| `mlx-vlm` / `mlx-audio` | — (experimental) | Multimodal and audio model workloads via `airlean.targets.mlx_multimodal` |

Any other program that dispatches Metal compute work through the Metal API is recorded too;
its kernels are interpreted when their AIR can be located: the shipped metallib, the captured
source, or an AIR index ([architecture.md](architecture.md)). Kernels of Apple's own
frameworks (libraries under `/System/`, such as MPS and MPSGraph) are replayed on the GPU but
not interpreted unless `--apple-air` is given; their findings are capped at SUSPECT.

## Support windows

| Dependency | Support window | Policy |
|---|---|---|
| Python | Active CPython minor versions `>=3.11` | Older minor versions are dropped no earlier than their upstream security end-of-life (with a release note). |
| macOS | Wheel deployment target is macOS 15+ (`macosx_15_0_arm64`); best-effort on the current and previous major releases on Apple Silicon (`expected` tier above) | Only builds listed in `airlean.tools.doctor.TESTED` (currently full profiles on Apple M4 Pro & M6 / macOS 27.2 (26B123) and Apple M5 Pro / macOS 27.3 (26C62 & 26C91), and partial 7/9 profiles on Apple M1 & M2 / macOS 26.7 (25G342) & 27.2 (26B131)) are tested and validated for their verified MEASURED rules; unverified rules and other builds cap MEASURED rules at `SUSPECT`. |
| Xcode / Metal toolchain | Current major Xcode release and the previous major release | Tested with Metal toolchains 32023.922 and 32023.928 (Metal 4.1). |
| AIRLean releases | `main` and latest `1.x` release | Security fixes and false-positive demotions ship on `main` and the latest `1.x` release line. |

## Offline operation and telemetry

By default, AIRLean runs offline and collects no telemetry:

- `check`, `record`, `analyze` (and its `analyse` alias), `kernel`, `init`, `verify-opt`, `explain`,
  `export`, `report`, `report-fp`, `diff`, `merge`, `stream`, `osv`, `diagnose`, `verify`, `prove`,
  `doctor`, `demo`, `selftest`, `rec`, `perf`, `nan-origin`, `env`, `clean`, `completion`, `setup`
  (without `--mlx-air`), and `airlean dev` subcommands other than `hunt` make no network
  connections and collect no telemetry.
- Recordings, caches, and findings stay local under `out/` (or `~/.cache/airlean` for an installed
  wheel, or `$AIRLEAN_OUT`).
- Network access occurs only when you explicitly invoke commands that fetch external sources or
  tools (`airlean setup --mlx-air`, `airlean dev hunt`, `xcodebuild -downloadComponent MetalToolchain`,
  or `pip`/`uv` package installation).

## Stability

AIRLean's version is MAJOR.MINOR.PATCH. From `1.0.0` on, the contracts below are enforced on `main` via
`tests/cli/test_contracts.py` and change only compatibly within a major version: a minor release may
add to them, and only a new major version may break them (with the narrow soundness exception noted
under *Breaking changes* below). A patch release fixes bugs (including false-positive demotions,
which are not part of the frozen contract) and adds no new contract surface.

| Contract | Version | Specification | Frozen copy and test |
|---|---|---|---|
| Command line: the user commands of `airlean --help` and their flags | the package version | [usage.md](usage.md) | the `cli` part of `tests/contracts/api-v1.json` |
| pytest plugin options (`--airlean*`) | the package version | [api.md](api.md#pytest-plugin) | the `pytest` part of `tests/contracts/api-v1.json` |
| [Exit codes](usage.md#exit-codes) 0-4 and their precedence | the package version | [usage.md#exit-codes](usage.md#exit-codes) | `tests/cli/test_contracts.py`, `tests/cli/test_cli_exit.py` |
| Findings document (`--json`) | `schema_version` 1 | [schema/findings-v1.json](schema/findings-v1.json), [findings.md](findings.md) | `tests/contracts/findings-v1.json` |
| Auxiliary JSON outputs (`doctor`, `explain`, `diff`, `stream`, `osv`, `diagnostics`, `hw-profile`) | `schema_version` 1 (`osv` follows the OSV standard `1.6.0`; additive-compatible in `1.x`) | `docs/schema/*-v1.json` | `tests/contracts/*-v1.json`, `tests/cli/test_contracts.py` (backward-extension checks on all `AUX_SCHEMAS`; Draft 2020-12 live-output validation for `findings`/`stream`/`diff`/`osv`/`diagnostics`/`recording` in `test_contracts.py`, for `doctor`/`explain` in `tests/core/test_machine_surface.py`, and for `hw-profile` in `tests/cli/test_hw_profiles.py`) |
| [Recording format](recording-format.md) | `format_version` 2.5 (2.x reads every older version) | [recording-format.md](recording-format.md) | `tests/contracts/recording-v2.json` and the corpus `tests/fixtures/formats/`, one recording per version |
| Python API: `airlean.__all__` and the names [api.md](api.md) lists | the package version | [api.md](api.md) | the `python` part of `tests/contracts/api-v1.json` |
| The recorder's exported C functions (`mtlrec_*`, found with `dlsym`) | the package version | [api.md](api.md#the-recorders-exported-functions) | the `c` part of `tests/contracts/api-v1.json` |
| Gate snapshots (`tests/golden/`, `tests/golden/gpu/`, read by `airlean selftest`) | format 1 | [benchmark.md](benchmark.md#snapshot-format) | `tests/cli/test_contracts.py` |

`tests/cli/test_contracts.py` (GPU-free, in the fast suite) compares each contract offline against its
frozen copy in `tests/contracts/`, so a breaking change fails before it merges. The frozen copies
change only by addition. JSON outputs without a frozen schema in
`docs/schema/` (`airlean perf`, `airlean kernel --spec` batch summaries, witness certificates (`--witness DIR`),
`airlean prove --json`, and `airlean rec pack` manifests) are provisional in `1.0` and may gain or
reshape keys in `1.x`.

### Compatible changes

These need no new major version and no change to the frozen copies. The tests check that what
the frozen version requires is still there, with its type and meaning; they do not forbid
additions. Work that adds an output channel (e.g., performance findings or findings about Apple
frameworks; advisory patches already use `advisory_patch` in `explain-v1.json`) adds keys and
kinds in this way.

- Command line: a new command, a new flag, a new value of a flag that takes a list.
- Findings document: a new key anywhere, including in `details` and the coverage block; a new
  finding kind; a new `stats` counter. Readers must ignore keys and kinds they do not know.
  `schema_version` stays 1.
- Recording format: a new minor version, which adds fields, files, events, meta phases or notes
  that an older reader may ignore. Every version stays readable (below).
- Python API: a new name; a new keyword argument with a default; a new dataclass field with a
  default (pass dataclass fields that have a default by keyword: their order is not part of the
  contract); a new method; a new attribute.
- Gate snapshots: a new key in a launch entry; the change that adds it rewrites the snapshots
  with `--update`.

### Breaking changes

Only in a new major version, after a deprecation:

- removing or renaming a command, flag, key, name, parameter, field or exit code, or giving one
  another type or meaning;
- a new exit code, or a new precedence between the codes;
- a new tier, or a new value of any other closed list (`enum` or `const` in the schema);
- a parameter that becomes required, a new parameter without a default, positional parameters
  in another order, a switch (`None`, `True`, `False`) default that changes;
- a new major recording format version (it changes a field so that an older reader would read
  it wrong), and a new `requires` feature, which an older reader refuses (exit 4) instead of
  misreading. A soundness fix may need either one in a minor release; the release notes then
  say so;
- gate snapshots: `"format": 2` for a change of what a key means (version 1 has no `format`
  key).

Tuning values (time limits, worker counts, byte budgets, sampling) are not part of the
contract and may change in a minor release.

### Deprecation

A command, flag, key, name or parameter that is to go is first deprecated: it keeps working
for at least one minor release, and the release notes say what replaces it. A deprecated flag
prints one line on stderr naming its replacement; a deprecated Python name
raises `DeprecationWarning`; a deprecated key of the findings document says "deprecated" in its
schema description and is still written. Removal comes with the next major version.

Recordings are users' data: format `2.5` (and every earlier `2.x` and `1.x` recording) stays
readable across `1.x` and future major versions. Unversioned legacy `v0` recordings remain readable
in `1.x` (deprecated; never written). AIRLean never writes an old format and never upgrades a
recording in place; it refuses a newer major version or an unknown `requires` feature with exit 4.

### Not part of the contract

- Verdicts. A patch release may report new bugs, or demote a finding kind to SUSPECT after a
  false positive ([findings.md](findings.md#false-positive-reports)).
- The printed report text; scripts should read the `--json` document instead.
- The internal stdin/stdout JSON protocols of the 12 Lean tools (`airlean.lean.exe.EXES`, dispatched by
  `airlean-bin`) and the per-run resume journal (`airlean/engine/journal.py`, schema version 1).
- Developer commands (`airlean --help` lists them apart), modules and names not listed above,
  environment variables of the recorder, the real-recording ledger (`tests/golden/ledger.json`).

### Upgrading from `0.1.0b1`

Recordings created under the untagged pre-1.0 `0.1.0b1` development line (source checkouts; format
`≤ 2.5`) stay readable under `1.0.0`. Re-run analysis on any saved `0.1.0b1` findings under `1.0.0`
so results reflect the hardened Lean verdict seals, `hwGate` build checks, and recorder
commit-recheck rules.

### 1.x stability and preview checkers

From `1.0.0` on, all contracts in the stability table above — the command line, exit codes,
findings schema v1, recording format readability, Python API, recorder C exports, and gate
snapshots — apply in full and are enforced on every commit by `tests/cli/test_contracts.py`.

The 14 checkers listed in [findings.md](findings.md#preview-gate-findingsgate_preview) remain
explicitly in preview: without `--preview`, their
CONFIRMED and DEFINITE verdicts stay capped at SUSPECT — or at their earlier tier for checkers
that only promote an already-confirmed/definite finding (`previewCap` in `lean/AIRLean/Verdict/Guards.lean`) —
so they cannot affect default `CONFIRMED`/`DEFINITE` verdicts (gated per hardware build by the
declarative profiles under `airlean/hw/profiles/`, currently full on Apple M4 Pro & M6 / macOS 27.2
(26B123) and Apple M5 Pro / macOS 27.3 (26C62 & 26C91), and partial 7/9 on Apple M1 & M2 / macOS 26.7 (25G342) & 27.2 (26B131); see [findings.md](findings.md)) until they are graduated in a `1.x` minor release.
