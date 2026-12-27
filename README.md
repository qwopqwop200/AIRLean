<!-- pypi-img: AIRLean: Apple Metal GPU bug finder verified in Lean 4 | docs/assets/airlean-banner.svg | 720 -->
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/airlean-banner.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/airlean-banner-light.svg">
    <img alt="AIRLean: Apple Metal GPU bug finder verified in Lean 4" src="docs/assets/airlean-banner.svg" width="720">
  </picture>
</p>
<!-- /pypi-img -->

<p align="center">
  <a href="https://pypi.org/project/airlean/"><img alt="PyPI" src="https://img.shields.io/pypi/v/airlean.svg"></a>
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  Apple Metal GPU bug finder and formal verifier in Lean 4: GPU replay, compiled AIR evaluation, and fail-closed verdicts.<br>
  <a href="#quick-start">Quick start</a> · <a href="#what-shader-validation-misses">Why AIRLean</a> · <a href="#how-it-works">How it works</a> · <a href="#bugs-found">Bugs found</a> · <a href="#usage">Usage</a> · <a href="#scope--limitations">Scope</a> · <a href="docs/usage.md">Docs</a>
</p>

Metal Shader Validation checks only whole-buffer bounds, letting missing-barrier races, thread-local `alloca` overflows, inactive SIMD lane reads, and cross-chip drift pass silently. AIRLean works on any Apple Metal workload (Swift, C++, Rust, Python, standalone `.metal`/`.metallib`, compute, render/mesh, ray-tracing, Metal 4, and ML frameworks like MLX, PyTorch MPS, or `llama.cpp`). It records unmodified runs via `DYLD_INSERT_LIBRARIES`, replays launches on the GPU, and evaluates the compiled AIR in Lean 4 so only machine-checked findings reach `CONFIRMED` or `DEFINITE`; uncertain cases fail closed to `SUSPECT`.

<p align="center"><img alt="AIRLean terminal demo" src="docs/assets/airlean-demo.gif" width="800"><br><sub>Live terminal capture (<a href="docs/assets/airlean-demo.mp4">MP4 video</a>)</sub></p>

## Quick start

Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain (`xcodebuild -downloadComponent MetalToolchain`), and non-SIP Python 3.11+ (uv, Homebrew, or conda; `/usr/bin/python3` cannot be recorded). The `macosx_15_0_arm64` wheel bundles `airlean-bin`, `airlean-metal-host`, and CaDiCaL with no `elan` needed.

```bash
uv venv --python 3.12 .venv && source .venv/bin/activate && uv pip install airlean
airlean doctor --probes && airlean demo
```

<details>
<summary>Install from source (contributors; requires <a href="https://github.com/leanprover/elan">elan</a>, ~1.7 GB in <code>lean/.lake</code>)</summary>

```bash
git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean
uv venv --python 3.12 .venv && source .venv/bin/activate && uv pip install -e ".[test]" && airlean setup --lean
```
</details>

`airlean demo` runs a built-in buggy/fixed Metal pair natively in Lean 4 (exits `0`):

```text
AIRLean Native Demo (100% Lean 4, zero Python)
1. Buggy kernel (`airlean_demo_buggy`): 1 finding(s) [PASS: oob-write DEFINITE proved]
2. Fixed kernel (`airlean_demo_fixed`): 0 finding(s) [PASS: 0 findings]
```

`airlean check -- python docs/examples/demo.py mlx-race` catches a missing barrier in MLX (exits `1`):

```text
AIRLean Native Pipeline (out/recordings/check.jsonl)
Status: findings (exit 1)
Coverage: 0/2 full
Findings: 2
  [DEFINITE] race in custom_kernel_reverse64_float_float (line 17): race
  [DEFINITE] race in custom_kernel_reverse64_float_float (line 21): race
```

## What Shader Validation misses

| Bug class | Shader Validation | AIRLean |
|---|---|---|
| Device / constant / whole-threadgroup OOB | Catches | Stage A (`CONFIRMED`) + Stage B thread & AIR line witness (`DEFINITE`) |
| Missing `threadgroup_barrier`, intra-kernel races | Misses | Stage B Lean evaluator + witness replay (`DEFINITE`, [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010)) |
| Thread-local `alloca` & per-variable threadgroup OOB | Misses | Stage B Lean evaluator (`DEFINITE`, [mlx#4772](https://github.com/ml-explore/mlx/pull/4772)) |
| Inactive SIMD lane reads (`simd_shuffle*`, 64-bit emu) | Misses | Stage B Lean evaluator (`DEFINITE`, [pytorch#207536](https://github.com/pytorch/pytorch/pull/207536)) |
| Float-CAS signed-zero / subnormal update drops | Misses | Static AIR lint (`DEFINITE`) + fuzzer (`CONFIRMED`, [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890)) |
| Cross-chip drift & weak-memory litmus (M1-M6, NAX) | Misses | Hardware profiles, `--target-profile`, `--diffexec`, `hw-litmus` ([docs/apple-gpu.md](docs/apple-gpu.md)) |
| Whole-archive `.metallib`, WebGPU, constant-time, ABI | Misses | Compiled Lean 4 `wavecheck` (`metallib-audit`, `webgpu-gate`, `const-time`, `kernel --abi-schema`) |

## How it works

<p align="center"><img alt="AIRLean architecture pipeline" src="docs/assets/pipeline.svg" width="860"></p>

| Stage | Role | Verdict tier |
|---|---|---|
| Stage A (`metal_host.m --replay`) | Replays recorded or standalone compute launches on the GPU under Metal Shader Validation and optional `--repeats` nondeterminism checks, preserving binding `offset`, `data_before`, `alloc_length`, `pointer_fixups`, `function_constants`, and `threadgroup_memory`; fails closed (`SUSPECT` or `not_run`) on invalid snapshots or unresolved fixups | `CONFIRMED` (GPU validation fault or nondeterminism on exact inputs) |
| Stage B (Lean AIR eval + `airlean-check` + lint) | Materializes recorded bindings, `function_constants`, `threadgroup_memory`, extents, and pointer fixups via `Rec.FinderCase`; runs `LeanEval.run`, then independently replays every `DEFINITE` witness through `AIRLean.Check.Replay.replay` (`airlean-check`) before issuing a seal, plus static `float-cas-compare` AIR lint | `DEFINITE` (witness independently replayed on real inputs) |
| Stage C/D, fuzzer & standalone checkers | End-to-end pipeline tools: optional `--symbolic` (SAT/LRAT), `--diffexec` (`StageD` GPU-vs-interpreter comparison), inter-dispatch launch/error checks, and `airlean fuzz` (standalone kernel + `--target torch\|mlx` differential fuzzer judged by `Fuzz.answerAll` + `FuzzGate`). Separate standalone JSON-RPC model checkers (`prove`, `verify-opt`, `metallib-audit`, `hw-litmus`, `wavecheck`) check pre-extracted specs/traces rather than end-to-end AIR lifting | Every strong finding passes `Verdict.Guards`/`FuzzGate`, `HwProfiles`, and independent decider seals (`Verdict.Seal`); `SUSPECT` hidden unless `--all` |

## Bugs found

[docs/bugs.md](docs/bugs.md) tracks 49 public bugs across 6 libraries: **41 benchmark re-detections** of known upstream bugs (Section B) and **8 new discoveries** (Section A, unreported or open when found †). Of the 8 new discoveries, **6 were found by differential fuzzing (`fuzz`)**, **1 by Stage A Metal Shader Validation (`gpu`)**, and **1 by Stage B AIR semantic evaluation (`sem`)**; upstream, 3 are fixed on main (2 via independent refactors), 3 MLX PRs were closed unmerged, 1 PyTorch PR was closed stale, and 1 remains open. Differential fuzzing is exposed natively via `airlean fuzz` (backed by Lean's `Fuzz.answerAll` + `FuzzGate` + `fuzzcheck` seals).

| Library | Representative bug | Found by (tier) | Upstream |
|---|---|---|---|
| PyTorch (MPS) † | `scatter_reduce` / `index_reduce` float-CAS drops signed-zero & subnormal updates | `fuzz` (`CONFIRMED`), `lint` (`DEFINITE`) | [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890) (fixed on main) |
| MLX † | nvfp4 `quantized_matmul` / `gather_qmm` column OOB read in partial 32-wide tiles | `gpu` (`CONFIRMED`) | [mlx#5107](https://github.com/ml-explore/mlx/pull/5107) (closed unmerged) |
| mlx-lm | Fused `kl_div_loss` / `js_div_loss` missing barrier corrupts 17-25% of rows | `sem` race (`DEFINITE`) | [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010) (fixed on main) |
| llama.cpp / ggml | Metal `SOLVE_TRI` exceeds 64 KiB threadgroup memory (`inf`/`NaN` outputs) | `launch-limit` (`DEFINITE`) | [llama.cpp#32621](https://github.com/ggml-org/llama.cpp/issues/32621) (reported) |
| candle | K-quant `mul_mv` (`q5_K`, `q6_K`) reads past `src0` | `gpu` (`CONFIRMED`) | [candle#3863](https://github.com/huggingface/candle/issues/3863) (reported; PR #3880) |
| tinygrad | In-place padded shift scheduled with intra-kernel race | `sem` race (`DEFINITE`) | fixed on main ([840de9f](https://github.com/tinygrad/tinygrad/commit/840de9f)) |

<details>
<summary>Reproduce MLX 0.32.4 thread-local OOB (<code>ml-explore/mlx#4772</code>; exits 0 on MLX 0.32.5+)</summary>

```bash
airlean check -c "import mlx.core as mx; x = mx.random.normal((4, 16)); mx.eval(mx.fast.layer_norm(x, mx.ones((16,)), mx.zeros((16,)), 1e-5))"
```
```text
[DEFINITE] oob-write in layer_normfloat32 [library mlx 0.32.4] (AIR line 118) thread (3, 0, 0) of threadgroup (0, 0, 0): write of 4 bytes at offset -32 of alloca %13 ([8 x float]) in layer_normfloat32, size 32
  known bug: mlx#4772 (layer_norm fill loop writes past a thread-local array; ml-explore/mlx#4772)
```
</details>

## Usage

```bash
airlean check -- ./my_metal_app                                            # record & check any native Metal binary
airlean check my_script.py                                                 # auto-wraps Python workloads
airlean kernel shader.metal --kernel my_kernel --grid 1024 --threadgroup 256 --watch
airlean metallib-audit app.metallib                                        # audit an entire .metallib archive
airlean prove docs/examples/add.metal docs/examples/add.spec               # bounded spec proof
```

Also includes `airlean init --ci`, Python SDK (`airlean.check(fn)`, `with airlean.capture():`), `pytest --airlean`, composite Action ([`action.yml`](action.yml)), and `--format xcode`. [Exit codes](docs/usage.md#exit-codes): `0` clean, `1` finding, `2` usage, `3` untrusted, `4` tool/Lean error. Artifacts live in `out/` (checkout) or `~/Library/Caches/airlean` (wheel); clear with `airlean clean --yes`.

<details>
<summary>All CLI commands (<code>airlean --help</code> / <a href="docs/usage.md">docs/usage.md</a>)</summary>

| Commands | Purpose |
|---|---|
| `check`, `record`, `analyze`, `kernel`, `metallib-audit` | Record/analyse runs (`--target-profile`), check `.metal`/`.metallib` kernels (`--auto`, `--abi-schema`, `--tg-sweep`, `--watch`, `--msl-matrix`), audit `.metallib` archives |
| `prove`, `verify-opt`, `verify-det`, `webgpu-gate`, `const-time`, `hw-litmus` | Bounded spec proof, opt equivalence (`--cpu-ref`, `--dual-ad`, `--fp-cert`), determinism, WebGPU gate, constant-time, weak-memory litmus |
| `air-reduce`, `check-batch-invariant`, `explain`, `nan-origin`, `export`, `report-fp`, `verify`, `report`, `diff`, `merge`, `stream`, `rec`, `perf`, `osv`, `diagnose` | Reduction, `B=1` vs `B=K`, witness trace/verify, first `NaN`/`Inf`, repro/FP bundles, SARIF/JUnit/MD/HTML/Xcode reports, diffs, merges, stream, perf, OSV |
| `init`, `setup`, `doctor`, `demo`, `selftest`, `env`, `clean`, `completion`, `lint-report`, `verify-receipt`, `metal-info`, `wavecheck` | Scaffolding, Lean setup, host probes, demo, self-test, recorder env, cleanup, completions, report lint, receipts, GPU info, Wave 1-9 ops |
</details>

## Overhead

Median of 3 warm-cache runs (including startup) on Apple M4 Pro (14-core CPU, 48 GB, macOS 27.2 `26B123`, `airlean 1.3.1`):

| Workload | Dispatches | Plain | `record` | `check` | Disk |
|---|---:|---:|---:|---:|---:|
| MLX 0.32.4: custom Metal kernel (`demo.py mlx-race`) | 2 | 0.25 s | 0.51 s | 2.1 s | 63 KB |
| PyTorch 2.9.1 MPS: 3-layer CNN, batch 4 | 30 | 0.80 s | 1.03 s | 14.3 s | 15 MB |
| MLX 0.32.4: 2-layer 4-bit Llama, 8 tokens | 554 | 0.30 s | 0.59 s | 50.3 s | 4.0 MB |

<sub>Built-in commands on the same host: <code>airlean demo</code> 0.21 s, <code>airlean kernel</code> 0.22 s, <code>airlean prove</code> 0.31 s, <code>native-suite</code> (37 suites) 0.24 s, <code>AxiomAudit</code> 1.38 s, <code>StatementsAudit</code> 5.19 s.</sub>

## Scope & limitations

| Area | Details |
|---|---|
| Lean core | `546` `.lean` files (`187,142` lines; `321` files / `96,562` lines in `AirleanBin`), `0` `sorry` / `partial def`. `AxiomAudit` checks `2,113` theorems (3 standard axioms only); `StatementsAudit` checks `77` headline / `57` `Trust.citedTheorems` / `43,138` core theorems. Trust base: `interpose.m`, `metal_host.m`, Apple Metal stack, AIR parser, glue, `EvalDriver.runTg`, probes ([docs/lean.md](docs/lean.md)). |
| Hardware profiles | `8` profiles in `lean/profiles/*.json` (4 full on M4 Pro, M5 Pro, M6; 4 partial on M1, M2). Other chips/builds cap measured rules at `SUSPECT` while spec rules stay `DEFINITE`/`CONFIRMED` ([docs/compat.md](docs/compat.md)). |
| 1.x stability | CLI flags, exit codes `0`-`4`, `findings-v1`, frozen `docs/schema/*-v1.json`, `2.x` recordings, Python SDK, `pytest --airlean*`, and `mtlrec_*` C exports stay backward-compatible; `perf`/`prove --json`/`--witness` and `--preview` checkers are provisional ([docs/compat.md](docs/compat.md)). |
| Limits | Checks recorded shapes (fuzzer explores unseen shapes); Apple MPS/MPSGraph gets GPU replay only (`SUSPECT`); graphics/ray-tracing use conservative `Lvl.apx` taint in Stage B; standalone textures replay zero-filled; `--diffexec` samples 4 launches by default (max 50). |

## Documentation & license

[Usage](docs/usage.md) · [Examples](docs/examples/README.md) · [Analyses](docs/analyses.md) · [Architecture](docs/architecture.md) · [Lean proofs](docs/lean.md) · [Apple GPU](docs/apple-gpu.md) · [Compatibility](docs/compat.md) · [Bugs](docs/bugs.md) · [Developer](docs/developer.md) · [Contributing](.github/CONTRIBUTING.md) · [Security](.github/SECURITY.md)

Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Initial design drew ideas from TensorLean (no TensorLean code included). Apple, Metal, and macOS are trademarks of Apple Inc.; PyTorch is a trademark of The Linux Foundation; Lean is a trademark of Lean FRO, LLC. Not affiliated with or endorsed by Apple Inc., the MLX project, the PyTorch Foundation, or Lean FRO.
