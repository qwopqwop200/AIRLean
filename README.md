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
  Apple Metal GPU bug finder with Lean 4 verified verdicts for MLX, PyTorch MPS, <code>llama.cpp</code>, and general Metal workloads.<br>
  <a href="#quick-start">Quick start</a> · <a href="#what-shader-validation-misses">Why AIRLean</a> · <a href="#bugs-found">Bugs found</a> · <a href="#how-it-works">Architecture</a> · <a href="#usage">Usage</a> · <a href="#scope--limitations">Limitations</a> · <a href="docs/usage.md">Docs</a>
</p>

---

Metal Shader Validation checks whole-buffer bounds, so missing `threadgroup_barrier` calls, private `alloca` overflows, inactive SIMD lane reads, and cross-chip drift slip past silently. AIRLean records unmodified Python, C++, or Swift runs via `DYLD_INSERT_LIBRARIES`, replays launches on the GPU, and evaluates the compiled Metal AIR in Lean 4 so only Lean-accepted findings reach `CONFIRMED` or `DEFINITE` (`0` false positives across 28 judged fixed-twin controls).

```bash
pip install airlean        # macOS arm64 wheel bundles Lean + CaDiCaL (no elan needed)
airlean demo               # runs a built-in buggy/fixed Metal pair in Lean 4
airlean check my_model.py  # records & checks any MLX, PyTorch MPS, or llama.cpp run
```

<sub>Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain, and a non-SIP Python 3.11+ (uv, Homebrew, or conda).</sub>

<p align="center">
  <img alt="AIRLean terminal demo" src="docs/assets/airlean-demo.gif" width="800"><br>
  <sub>Live terminal capture (<a href="docs/assets/airlean-demo.mp4">MP4 video</a>)</sub>
</p>

## What Shader Validation misses

| Bug class | Metal Shader Validation | AIRLean |
|---|---|---|
| Device / constant buffer OOB, whole-threadgroup OOB | Catches | Stage A (`CONFIRMED`) + Stage B thread & AIR line witness (`DEFINITE`) |
| Missing `threadgroup_barrier`, intra-kernel races | Misses | Stage B Lean evaluator + witness replay (`DEFINITE`, [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010)) |
| Thread-local `alloca` OOB & per-variable threadgroup OOB | Misses | Stage B Lean evaluator (`DEFINITE`, [mlx#4772](https://github.com/ml-explore/mlx/pull/4772)) |
| Inactive SIMD lane reads (`simd_shuffle*`, emulated 64-bit) | Misses | Stage B Lean evaluator (`DEFINITE`, [pytorch#207536](https://github.com/pytorch/pytorch/pull/207536)) |
| Float-CAS signed-zero / subnormal update drops | Misses | Static AIR lint (`DEFINITE`) + fuzzer (`CONFIRMED`, [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890)) |
| Cross-chip drift & weak-memory litmus (48 KiB cliff, M5 NAX, M6 non-FTZ) | Misses | Hardware profiles, `--target-profile`, `--diffexec`, `hw-litmus` ([docs/apple-gpu.md](docs/apple-gpu.md)) |
| Whole-archive `.metallib`, WebGPU safety, constant-time, host ABI skew | Misses | Compiled Lean 4 `airlean-bin wavecheck` (`metallib-audit`, `webgpu-gate`, `const-time`, `kernel --abi-schema`) |

## Quick start

Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain (`xcodebuild -downloadComponent MetalToolchain`), and a non-SIP Python 3.11+ (`/usr/bin/python3` cannot be recorded). The `macosx_15_0_arm64` wheel bundles `airlean-bin`, `airlean-metal-host`, and CaDiCaL with no `elan` needed.

```bash
uv venv --python 3.12 .venv && source .venv/bin/activate
uv pip install airlean mlx       # or `pip install airlean`; add `torch` for PyTorch
airlean doctor --probes && airlean demo
```

<details>
<summary><strong>Install from source (contributors)</strong></summary>

Requires [elan](https://github.com/leanprover/elan) (`brew install elan-init`); `airlean setup --lean` builds `airlean-bin` and the Lean 4 library (~1.5 GB in `lean/.lake`, [docs/lean.md](docs/lean.md)).

```bash
git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean
uv venv --python 3.12 .venv && source .venv/bin/activate
uv pip install -e ".[test]" mlx && airlean setup --lean
```
</details>

`airlean demo` runs a self-contained buggy/fixed Metal pair natively in Lean 4 (exits `0`):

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

## How it works

<p align="center"><img alt="AIRLean architecture pipeline" src="docs/assets/pipeline.svg" width="860"></p>

1. Stage A replays recorded compute, offscreen render, ray-tracing, and GPU-written ICB launches via `lean/ffi/metal_host.m` under Metal Shader Validation and repeats launches with identical inputs to expose nondeterministic races.
2. Stage B evaluates compiled Metal AIR in Lean 4 to catch silent UB: thread-local `alloca` OOB, missing-barrier and atomic-order races (`Check/SyncRace.lean`), uninitialised reads, integer overflow, barrier divergence, Metal 4 tensor ops, visible function tables, and conservative taint for graphics and ray-tracing built-ins.
3. Stage C (`--symbolic` SAT check), Stage D (`--diffexec` GPU-vs-interpreter diff), portability/hazard checks (`--target-profile`, launch limits, inter-dispatch/Metal 4/bindless), `wavecheck` (`metallib-audit`, `verify-det`, `webgpu-gate`, `const-time`), `hw-litmus`, and the float64 differential fuzzer all route verdicts through compiled Lean 4 deciders.

| Tier | Meaning | Printed by default |
|---|---|---|
| `CONFIRMED` | Observed on the real GPU (shader-validation error, nondeterministic output, or reference mismatch) | Yes |
| `DEFINITE` | Lean AIR evaluator proves a concrete fault on real inputs with no guessed values, or a Lean-checked static/launch/symbolic/API rule fires | Yes |
| `SUSPECT` | Relies on guessed data, unvalidated hardware assumptions, or a pattern that may be benign | Only with `--all` |

## Bugs found

[docs/bugs.md](docs/bugs.md) tracks 49 public bugs across 6 libraries: 8 unreported or still open upstream when found ([Section A](docs/bugs.md#a-found-by-airlean-unreported-or-still-open-upstream-when-found)) and 41 known upstream bugs re-found without bug-specific rules ([Section B](docs/bugs.md#b-known-upstream-bugs-re-found-without-bug-specific-rules-tool-validation)); 35 are fixed upstream (counting `B-torch200736`, where `expm1` stays xfailed in `#200952`) and 14 are open, closed unmerged, closed stale, or xfail markers, alongside a merged `IQ2_K` threadgroup memory fix in [ik_llama.cpp#3265](https://github.com/ikawrakow/ik_llama.cpp/pull/3265). Across 30 fixed-twin controls, AIRLean reports `0` `CONFIRMED`/`DEFINITE` false positives (28 `clean`, 2 `not-analysed`; rule-of-three 95% upper bound `3/28 = 10.7%`; [docs/apple-gpu.md](docs/apple-gpu.md#summary)), with 61 regression rules in [Section C](docs/bugs.md#c-false-positives-and-soundness-fixes-kept-as-regressions).

| Library | Representative bug | Found by (tier) | Upstream |
|---|---|---|---|
| PyTorch (MPS) † | `scatter_reduce` / `index_reduce` float-CAS drops updates on signed zero & subnormals | `fuzz` (`CONFIRMED`), `lint` (`DEFINITE`) | [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890) (fixed on main) |
| MLX † | nvfp4 `quantized_matmul` / `gather_qmm` column OOB read in partial 32-wide tiles | `gpu` (`CONFIRMED`) | [mlx#5107](https://github.com/ml-explore/mlx/pull/5107) (closed unmerged) |
| mlx-lm | Fused `kl_div_loss` / `js_div_loss` missing barrier corrupts 17-25% of rows | `sem` race (`DEFINITE`) | [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010) (fixed on main) |
| llama.cpp / ggml | Metal `SOLVE_TRI` exceeds 64 KiB threadgroup memory (`inf`/`NaN` outputs) | `launch-limit` (`DEFINITE`) | [llama.cpp#32621](https://github.com/ggml-org/llama.cpp/issues/32621) (reported) |
| candle | K-quant `mul_mv` (`q5_K`, `q6_K`) reads past `src0` | `gpu` (`CONFIRMED`) | [candle#3863](https://github.com/huggingface/candle/issues/3863) (reported; PR #3880) |
| tinygrad | In-place padded shift scheduled with intra-kernel race | `sem` race (`DEFINITE`) | fixed on main ([840de9f](https://github.com/tinygrad/tinygrad/commit/840de9f)) |

<sub>† Unreported or still open upstream when found (8 total in Section A), alongside `mx.fast.layer_norm` thread-local OOB ([mlx#4772](https://github.com/ml-explore/mlx/pull/4772)), multi-block sort races ([mlx#4807](https://github.com/ml-explore/mlx/pull/4807)), and PyTorch `_weight_int8pack_mm` missing barriers ([pytorch#207900](https://github.com/pytorch/pytorch/pull/207900)).</sub>

<details>
<summary><strong>Reproduce a known MLX 0.32.4 bug (<code>ml-explore/mlx#4772</code>)</strong></summary>

```bash
airlean check -c "import mlx.core as mx; x = mx.random.normal((4, 16)); mx.eval(mx.fast.layer_norm(x, mx.ones((16,)), mx.zeros((16,)), 1e-5))"
```
```text
[DEFINITE] oob-write in layer_normfloat32 [library mlx 0.32.4] (AIR line 118) thread (3, 0, 0) of threadgroup (0, 0, 0): write of 4 bytes at offset -32 of alloca %13 ([8 x float]) in layer_normfloat32, size 32
  known bug: mlx#4772 (layer_norm fill loop writes past a thread-local array; ml-explore/mlx#4772)
```
On MLX 0.32.5+, the same command exits `0`.
</details>

## Usage

Passing a `.py` script auto-wraps with the active non-SIP Python; pass `-- .venv/bin/python ...` for another interpreter or binary. See the [2-minute walkthrough](docs/usage.md#2-minute-walkthrough) for a full session.

```bash
airlean check my_training_step.py                                          # record & check
airlean record run.jsonl my_script.py && airlean analyze run.jsonl --report report.md
airlean init --ci                                                          # scaffold .airlean.toml + CI
airlean kernel shader.metal --kernel my_kernel --grid 1024 --threadgroup 256 --watch
airlean prove docs/examples/add.metal docs/examples/add.spec               # bounded spec proof
```

Also includes the Python SDK (`airlean.check(fn)`, `with airlean.capture():`), `pytest --airlean`, composite GitHub Action ([`action.yml`](action.yml), `uses: qwopqwop200/AIRLean@v1`), and `--format xcode` diagnostics. Exit codes: `0` clean, `1` finding, `2` usage error, `3` untrusted run, `4` tool/Lean error. Artifacts live in `out/` (checkout) or `~/Library/Caches/airlean` (wheel); remove with `airlean clean --yes`.

<details>
<summary><strong>All CLI commands</strong> (<code>airlean --help</code> / <code>docs/usage.md</code>)</summary>

| Commands | Purpose |
|---|---|
| `check`, `record`, `analyze` (`analyse`), `kernel`, `metallib-audit` | Record/analyse programs (`--target-profile`), check `.metal`/`.metallib` kernels (`--auto`, `--abi-schema`, `--tg-sweep`, `--watch`, `--msl-matrix`), or audit `.metallib` archives |
| `prove`, `verify-opt`, `verify-det`, `webgpu-gate`, `const-time`, `hw-litmus` | Bounded spec proof, optimization equivalence (`--cpu-ref`, `--dual-ad`, `--fp-cert`), determinism, WebGPU AIR gate, constant-time checks, and Apple Silicon weak-memory litmus tests |
| `air-reduce`, `check-batch-invariant`, `explain`, `nan-origin`, `export`, `report-fp`, `verify` | Backward-slice AIR reduction, `B=1` vs `B=K` checks, witness trace, first `NaN`/`Inf`, repro/FP bundles, and witness verification |
| `report`, `diff`, `merge`, `stream`, `rec`, `perf`, `osv`, `diagnose` | SARIF/JUnit/Markdown/HTML/Xcode reports, diffs, sharded merges, stream analysis, recording tools, perf facts, OSV 1.6.0 feed, and diagnostics |
| `init`, `setup`, `doctor`, `demo`, `selftest`, `env`, `clean`, `completion` | Scaffolding, toolchain/Lean build, host probes, built-in demo, self-test, recorder env, cleanup, and shell completions |
| `lint-report`, `verify-receipt`, `metal-info`, `wavecheck` | Report linting, `verify-opt` receipts, Metal GPU info, and direct Wave 1-9 Lean ops |
</details>

## Overhead

Local `airlean check --keep` timings (median of 3 warm-cache runs including interpreter startup on an idle Apple M4 Pro, 14-core CPU, 48 GB, macOS 27.2 `26B123`):

| Workload | Dispatches | Plain run | `airlean record` | `airlean check` | Recording on disk |
|---|---:|---:|---:|---:|---:|
| MLX 0.32.5: tiny Llama-style model, 4-bit weights, 8 tokens | 495 | 0.26 s | 0.60 s | 24 s | 13 MB |
| PyTorch 2.15.0 MPS: small CNN, batch of 4 | 23 | 0.78 s | 1.6 s | 6.1 s | 136 MB |
| llama.cpp b13115 `llama-completion`: stories15M q4_0, 4 tokens | 438 (12 snapshotted)\* | 3.9 s | 6.0 s | 174 s\* | 1.3 GB |

<sub>\* Hit the default `1 GiB` snapshot cap (`AIRLEAN_RECORD_MAX_BYTES`), leaving 426 dispatches without buffer snapshots; `1.3 GB` includes metadata and AIR libraries.</sub>

## Scope & limitations

- The Lean 4 core spans `546` `.lean` files (`187,142` lines; `504` under `lean/AIRLean/` with `172,940` lines; `321` files / `96,562` lines reachable from `AirleanBin`) with `0` `sorry` and `0` `partial def` under `lean/AIRLean/`. `lean/AxiomAudit.lean` audits `2,113` theorems and `106,409` constants against only `propext`, `Classical.choice`, and `Quot.sound`; `lean/StatementsAudit.lean` audits `77` headline contracts, `57` `Trust.citedTheorems`, `43,138` core theorems (`TrustedClosure`), and `1,752` `Cmd` constants. Proofs cover the Lean models, not the whole stack: `airlean/interpose.m`, `lean/ffi/metal_host.m`, Apple's Metal compiler/driver/GPU, the AIR parser, Python/C glue, `EvalDriver.runTg`, and hardware probes stay in the trust base ([docs/lean.md](docs/lean.md)).
- Hardware-measured rules are gated by `8` committed profiles in `lean/profiles/*.json`: 4 full (9/9 rules + math tables) on Apple M4 Pro, Apple M5 Pro (2 builds), and Apple M6, plus 4 partial (7/9 rules + `AIRLMT02` math tables, 48 KiB cliff) on Apple M1 (2 builds) and Apple M2 (2 builds). On other chips (M3) or builds, `hwGate` caps measured rules at `SUSPECT` while spec-only rules stay `DEFINITE`/`CONFIRMED` ([docs/compat.md](docs/compat.md#contributing-hardware-profiles-and-nax-layouts)).
- Across `1.x`, CLI flags, exit codes `0`-`4`, `findings-v1` and frozen `docs/schema/*-v1.json` outputs, `2.x` recordings, the Python API, `pytest --airlean*`, and public `mtlrec_*` C exports stay backward-compatible ([docs/compat.md](docs/compat.md#stability)); `perf`/`prove --json`/`--witness` JSON outputs are provisional and the 14 `--preview` checkers stay capped by default.
- Findings cover recorded shapes and configs (the fuzzer explores unseen shapes). Apple MPS/MPSGraph kernels get GPU replay only (`SUSPECT`); graphics and ray-tracing replay in Stage A with conservative `Lvl.apx` taint in Stage B; standalone textures replay zero-initialized while buffer-backed 2D textures replay exact inputs; `--diffexec` samples 4 launches by default (up to 50).

## Documentation

| Page | Covers |
|---|---|
| [docs/usage.md](docs/usage.md) & [docs/examples/README.md](docs/examples/README.md) | 2-minute walkthrough, CLI flags, Python SDK, `pytest --airlean`, CI, Xcode, and runnable examples |
| [docs/analyses.md](docs/analyses.md) & [docs/architecture.md](docs/architecture.md) | Finding tiers, false-positive rules, symbolic execution, `airlean prove`, and pipeline architecture |
| [docs/lean.md](docs/lean.md) & [docs/apple-gpu.md](docs/apple-gpu.md) | Lean 4 proofs, trust base, Apple GPU quirks, benchmarks, and kernel coverage |
| [docs/compat.md](docs/compat.md) & [docs/bugs.md](docs/bugs.md) | Hardware/OS/library matrix, profile contributions, 1.x stability, and 49-bug ledger |

## Related work

| Project | Approach | Difference from AIRLean |
|---|---|---|
| [TensorLean](https://github.com/TensorLean/TensorLean) ([arXiv 2612.05654](https://arxiv.org/abs/2612.05654)) | PTX semantics in Lean + SMT; proves kernels race-free and spec-correct | Static and spec-driven on NVIDIA; AIRLean checks recorded Metal launches without a spec |
| [lean_kernel_verify](https://github.com/facebookresearch/lean_kernel_verify) | Translates PTX to a small IR; Lean decides verdicts on concrete inputs | Closest design; NVIDIA Triton/CuTe with hand-written case files and no GPU replay |
| [tx-verify](https://github.com/mlc-ai/tx-verify) | Lean model of PTX with per-kernel assumptions | Static, NVIDIA |
| [fencepost](https://github.com/jacksonking109/fencepost) | Injected Metal library checking races between encoders | Inter-encoder ordering only; does not inspect kernel internals |
| [Oclgrind](https://github.com/jrprice/Oclgrind), [GPUVerify](https://github.com/mc-imperial/gpuverify), [Faial](https://gitlab.com/umb-svl/faial), compute-sanitizer | Interpreters, static verifiers, and sanitizers for OpenCL/CUDA | Other platforms; no Lean verdicts |

## Contributing & license

Bug reports, false-positive reports, and PRs are welcome; see [CONTRIBUTING.md](.github/CONTRIBUTING.md) (include `airlean --version`) and [SECURITY.md](.github/SECURITY.md) for security or unreported upstream bugs. Licensed under Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Initial design drew ideas from TensorLean; no TensorLean code is included. Apple, Metal, and macOS are trademarks of Apple Inc.; PyTorch is a trademark of The Linux Foundation; Lean is a trademark of Lean FRO, LLC. Not affiliated with or endorsed by Apple Inc., the MLX project, the PyTorch Foundation, or Lean FRO.
