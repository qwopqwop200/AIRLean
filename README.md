<!-- pypi-img: AIRLean: Apple Metal GPU bug finder with Lean 4 deciders | docs/assets/airlean-banner.svg | 720 -->
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/airlean-banner.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/airlean-banner-light.svg">
    <img alt="AIRLean: Apple Metal GPU bug finder with Lean 4 deciders" src="docs/assets/airlean-banner.svg" width="720">
  </picture>
</p>
<!-- /pypi-img -->

<p align="center">
  <a href="https://pypi.org/project/airlean/"><img alt="PyPI" src="https://img.shields.io/pypi/v/airlean.svg"></a>
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  Apple Metal GPU bug finder with compiled Lean 4 deciders. Runs GPU replay, AIR evaluation, and fail-closed verdicts.<br>
  <a href="#quick-start">Quick start</a> · <a href="#what-shader-validation-misses">Why AIRLean</a> · <a href="#how-it-works">How it works</a> · <a href="#bugs-found">Bugs found</a> · <a href="#usage">Usage</a> · <a href="#scope--limitations">Scope</a> · <a href="docs/usage.md">Docs</a>
</p>

Metal Shader Validation checks only whole-buffer bounds. Missing-barrier races, thread-local `alloca` overflows, inactive SIMD lane reads, and cross-chip drift pass silently. AIRLean works on any Apple Metal workload (Swift, C++, Rust, Python, standalone `.metal`/`.metallib`, compute, render/mesh, ray-tracing, Metal 4, and ML frameworks such as MLX, PyTorch MPS, or `llama.cpp`). It records unmodified runs via `DYLD_INSERT_LIBRARIES`, replays launches on the GPU, and evaluates the compiled AIR in Lean 4. Only machine-checked findings reach `CONFIRMED` or `DEFINITE`. It aims for zero false positives within the trust base, recorded launch, and active hardware profile. Uncertain cases fail closed to `SUSPECT`.

> **Breaking in v2.0.0.** AIRLean v2.0.0 removed standalone v1.x spec/JSON checkers (`prove`, `verify-opt`, `verify-receipt`, `wavecheck`, `hw-litmus`, `osv`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`) to focus on the core Metal GPU bug-finding pipeline. See [docs/compat.md](docs/compat.md#breaking-changes-in-v200).

<p align="center"><img alt="AIRLean terminal demo" src="docs/assets/airlean-demo.gif" width="800"><br><sub>Historical terminal capture (<a href="docs/assets/airlean-demo.mp4">MP4 video</a>)</sub></p>

## Quick start

Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain (`xcodebuild -downloadComponent MetalToolchain`), and non-SIP Python 3.11+ (uv, Homebrew, or conda). `/usr/bin/python3` cannot be recorded. The `macosx_15_0_arm64` wheel bundles `airlean-bin`, `airlean-metal-host`, and CaDiCaL with no `elan` needed.

```bash
# PyPI wheel (uv / pip)
uv venv --python 3.12 .venv && source .venv/bin/activate && uv pip install airlean

# Or Homebrew (prebuilt macosx_15_0_arm64 wheel in Homebrew python@3.12 venv)
brew tap qwopqwop200/airlean https://github.com/qwopqwop200/AIRLean
brew install airlean

airlean setup && airlean doctor --probes && airlean demo
```

Homebrew installs the prebuilt `macosx_15_0_arm64` release wheel into a Homebrew `python@3.12` virtualenv with no `elan` needed, and `Formula/airlean.rb` tracks the latest published GitHub Release.

<details>
<summary>Install from source (contributors, requires <a href="https://github.com/leanprover/elan">elan</a>)</summary>

```bash
git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean
uv venv --python 3.12 .venv && source .venv/bin/activate && uv pip install -e ".[test]" && airlean setup --lean
```

</details>

`airlean demo` runs a built-in Lean 4 demo (no Python target required) over a buggy/fixed Metal pair. It reports `oob-write` at `DEFINITE` on `airlean_demo_buggy`, reports `0` findings on `airlean_demo_fixed`, and exits `0`.

`airlean check -- python docs/examples/demo.py mlx-race` catches a missing barrier in MLX (exits `1`):

```text
AIRLean Native Pipeline (<tmpdir>/check.jsonl)
Status: findings (exit 1)
Coverage: 1/2 full
Findings: 2
  [DEFINITE] race in custom_kernel_reverse64_float_float (line 17): WAR race on threadgroup global @_ZZ35custom_kernel_reverse64_float_floatPU9MTLdeviceKfPU9MTLdevicefDv3_jS3_E4tile (other access at line 21)
  [DEFINITE] race in custom_kernel_reverse64_float_float (line 21): RAW race on threadgroup global @_ZZ35custom_kernel_reverse64_float_floatPU9MTLdeviceKfPU9MTLdevicefDv3_jS3_E4tile (other access at line 17)
```

## What Shader Validation misses

| Bug class | Shader Validation | AIRLean |
|---|---|---|
| Device / constant / whole-threadgroup OOB | Catches | Stage A (`CONFIRMED`) + Stage B thread & AIR line witness (`DEFINITE`) |
| Missing `threadgroup_barrier`, intra-kernel races | Misses | Stage B Lean evaluator + witness replay (`DEFINITE`, [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010)) |
| Thread-local `alloca` & per-variable threadgroup OOB | Misses | Stage B Lean evaluator (`DEFINITE`, [mlx#4772](https://github.com/ml-explore/mlx/pull/4772)) |
| Inactive SIMD lane reads (`simd_shuffle*`, 64-bit emu) | Misses | Stage B Lean evaluator (`DEFINITE`, [pytorch#207536](https://github.com/pytorch/pytorch/pull/207536)) |
| Float-CAS signed-zero / subnormal update drops | Misses | Static AIR lint (`DEFINITE`) + fuzzer (`CONFIRMED`, [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890)) |
| Render pass, fragment quad, mesh, tile, texture, VFT/IFT & ray-tracing hazards | Misses | Offscreen Stage A render replay, vertex/fragment/object/mesh/tile/VFT/IFT Stage B, spec-based render/Metal 4/RT hazards (`hazardcheck`), automatic `dispatch-race` & heap-alias checks, quad-uniformity & mesh lints (`verdictcheck`), standalone `race-texture` (`DEFINITE`) |
| Cross-chip drift & hardware quirks (M1-M6, NAX) | Misses | Hardware profiles, `--target-profile`, `--diffexec` ([docs/apple-gpu.md](docs/apple-gpu.md)) |
| `.metallib` container integrity & ABI checks | Misses | `airlean metallib-audit`, `airlean kernel --abi-schema` |

## How it works

<p align="center"><img alt="AIRLean architecture pipeline" src="docs/assets/pipeline.svg" width="860"></p>

| Stage | Role | Verdict tier |
|---|---|---|
| Stage A (`metal_host.m --serve` / `--replay`) | Replays recorded or standalone compute and offscreen render launches (with multi-stage attribution) through a persistent `airlean-metal-host --serve` supervisor/worker with completion-handler stderr fencing, LRU library/PSO caches, batched `nondet_repeats` (default `3`), and zero-copy `pread` `blob_path`. Preserves binding `offset`, `data_before`, `alloc_length`, `pointer_fixups`, reflection-verified `texture_fixups`, `function_constants`, and `threadgroup_memory`. Fails closed (`SUSPECT` or `not_run`) on invalid snapshots or unresolved fixups | `CONFIRMED` (GPU validation fault or nondeterminism on exact inputs) |
| Stage B (Lean AIR eval + `airlean-check` + lint) | Materializes recorded bindings, `function_constants`, `threadgroup_memory`, extents, and pointer/texture fixups via `Rec.FinderCase` (CPU render ICBs via `MTLIndirectRenderCommand` are expanded into regular `render` dispatches by `airlean/interpose/render_io.m` at recording time). Evaluates compute, vertex/fragment/object/mesh, tile (`imageblock`, `mem_threadgroup_imageblock`), `[[visible]]` VFT (`Devirt.mergeLinkedAirChecked`), and `[[intersection]]` IFT bodies across a parallel work-stealing pool (default `--workers 8`) with locally-scoped `EvalCache`, auto-sparse 64 KiB paged buffers (`> 512 KiB`), and exact-input `.represented` deduplication (disabled under `--strict-complete` / `--require-coverage`). Independently replays every `DEFINITE` witness (including standalone `race-texture`) through `AIRLean.Check.Replay.replay` (`airlean-check`) before sealing, and runs static AIR lints (`float-cas-compare`, fragment `quad-derivative-after-discard`, `mesh-output-oob`, `mesh-prim-count-race`) | `DEFINITE` (witness independently replayed on real inputs, or proved static AIR lint) |
| Stage C/D, hazards & fuzzer | Opt-in flags on `analyze`/`check` are `--symbolic` (all-threads SAT/LRAT via CaDiCaL) and `--diffexec` (`StageD` GPU-vs-interpreter comparison). Automatic `.events.jsonl` checks run launch-limit, GPU-error, render-pass (`hazard-render`), Metal 4 RT `accel_op`/`q_barrier` and ray-tracing (`hazard-rt`), and multi-op `dispatch-race` & heap-alias checks (tracking `device` and `constant` bindings, fail-closed on truncation or untracked spaces), sealed as `hazardcheck` (except `grid-axis-wrap` launch-limit findings, sealed as `verdictcheck`). Standalone `airlean-bin` deciders are `hazardcheck`, `apicheck`, `overflowcheck`, `nancheck` (`airlean nan-origin`), `monitorcheck`, and `coveragecheck`. Fuzzing runs via `airlean fuzz` for standalone kernels (Stage A/B/D + lints) and `--target torch\|mlx` framework differential fuzzing (judged by `Fuzz.answerAll` + `FuzzGate`). | Every strong finding passes `Verdict.Guards`/`FuzzGate`, `HwProfiles`, and independent decider seals (`Verdict.Seal`). `SUSPECT` is hidden unless `--all` |

## Bugs found

[docs/bugs.md](docs/bugs.md) tracks 50 public bugs across 7 libraries. That covers **41 benchmark re-detections** of known upstream bugs (Section B) and **9 new discoveries** (Section A, unreported or open when found †). Of the 9 new discoveries, **6 were found by differential fuzzing (`fuzz`)**, **1 by Stage A Metal Shader Validation (`gpu`)**, and **2 by Stage B AIR semantic evaluation (`sem`)**. Upstream, 4 are fixed on main (2 directly merged, 2 via independent refactors), 3 MLX PRs were closed unmerged, 1 PyTorch PR was closed stale, and 1 remains open. Differential fuzzing runs natively via `airlean fuzz` (`Fuzz.answerAll` + `FuzzGate` + `fuzzcheck` seals).

| Library | Representative bug | Found by (tier) | Upstream |
|---|---|---|---|
| ik_llama.cpp † | Metal `mul_mv_id` dispatches `IQ2_K` with 0-byte threadgroup memory (`shared_values` OOB write) | `sem` oob-write (`DEFINITE`) | [ik_llama.cpp#3265](https://github.com/ikawrakow/ik_llama.cpp/pull/3265) (fixed on main) |
| PyTorch (MPS) † | `scatter_reduce` / `index_reduce` float-CAS drops signed-zero & subnormal updates | `fuzz` (`CONFIRMED`), `lint` (`DEFINITE`) | [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890) (fixed on main) |
| MLX † | nvfp4 `quantized_matmul` / `gather_qmm` column OOB read in partial 32-wide tiles | `gpu` (`CONFIRMED`) | [mlx#5107](https://github.com/ml-explore/mlx/pull/5107) (closed unmerged) |
| mlx-lm | Fused `kl_div_loss` / `js_div_loss` missing barrier corrupts 17-25% of rows | `sem` race (`DEFINITE`) | [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010) (fixed on main) |
| llama.cpp / ggml | Metal `SOLVE_TRI` exceeds 64 KiB threadgroup memory (`inf`/`NaN` outputs) | `launch-limit` (`DEFINITE`) | [llama.cpp#32621](https://github.com/ggml-org/llama.cpp/issues/32621) (reported) |
| candle | K-quant `mul_mv` (`q5_K`, `q6_K`) reads past `src0` | `gpu` (`CONFIRMED`) | [candle#3863](https://github.com/huggingface/candle/issues/3863) (reported, PR #3880) |
| tinygrad | In-place padded shift scheduled with intra-kernel race | `sem` race (`DEFINITE`) | fixed on main ([840de9f](https://github.com/tinygrad/tinygrad/commit/840de9f)) |

<details>
<summary>Reproduce MLX 0.32.4 thread-local OOB (<code>ml-explore/mlx#4772</code>, exits 0 on MLX 0.32.5+)</summary>

```bash
airlean check -c "import mlx.core as mx; x = mx.random.normal((4, 16)); mx.eval(mx.fast.layer_norm(x, mx.ones((16,)), mx.zeros((16,)), 1e-5))"
```

```text
AIRLean Native Pipeline (<tmpdir>/check.jsonl)
Status: findings (exit 1)
Coverage: 6/13 full
Findings: 1
  [DEFINITE] oob-write in layer_normfloat32 (line 118): oob-write on alloca %13 ([8 x float]) in layer_normfloat32 at offset -32 (4B, size 32B)
```

</details>

## Usage

```bash
airlean check -- ./my_metal_app                                        # record & check any native Metal binary
airlean check -- .venv/bin/python my_script.py                         # record & check a Python workload
airlean kernel shader.metal --kernel my_kernel --grid 1024 --threadgroup 256
airlean metallib-audit app.metallib                                    # audit a .metallib archive
airlean fuzz --target torch --ops expm1,remainder --trials 4          # differential op fuzzing
```

Also includes `airlean init --ci`, Python SDK (`airlean.check(fn)`, `with airlean.capture():`), `pytest --airlean`, composite Action ([`action.yml`](action.yml)), and `--format xcode`. [Exit codes](docs/usage.md#exit-codes) are `0` clean, `1` finding, `2` usage, `3` untrusted, and `4` tool/Lean error. Python SDK/pytest artifacts live in `out/` (checkout), `~/Library/Caches/airlean` (wheel), or `$AIRLEAN_OUT`. Clear `./out/{recordings,cache,results}` (or `$AIRLEAN_OUT/...`) with `airlean clean --yes`.

<details>
<summary>All CLI commands (<code>airlean --help</code> / <a href="docs/usage.md">docs/usage.md</a>)</summary>

| Commands | Purpose |
|---|---|
| `check`, `record`, `analyze`, `kernel`, `metallib-audit`, `fuzz` | Record/analyze runs (`--target-profile`, `--symbolic`, `--diffexec`), check `.metal`/`.metallib` kernels (`--auto`, `--abi-schema`, `--tg-sweep`, `--msl-matrix`), audit `.metallib` archives, differential fuzzing |
| `explain`, `nan-origin`, `export`, `report-fp`, `verify`, `report`, `diff`, `merge`, `stream`, `rec`, `perf`, `diagnose` | Witness trace/verify, first `NaN`/`Inf`, repro/FP bundles, SARIF/JUnit/MD/HTML/Xcode reports, diffs, shard merges, segment streaming, recording ops, perf/diagnostics |
| `init`, `setup`, `doctor`, `demo`, `selftest`, `env`, `clean`, `completion`, `lint-report`, `metal-info` | Scaffolding, Lean setup, host probes, built-in demo, self-test, recorder env, cleanup, completions, report lint, GPU info |

</details>

## Overhead

v2.2.0 end-to-end wall-clock speedups measured on Apple M4 Pro (macOS 26) with `0` false positives across all workloads (`v2.1.0` vs `v2.2.0`). Speedups come from the persistent `airlean-metal-host --serve` supervisor/worker, parallel work-stealing AIR extraction and dispatch pool, locally-scoped `EvalCache`, auto-sparse 64 KiB paged buffers (`> 512 KiB`), and exact-input `.represented` deduplication.

| Workload | Mode | Dispatches | v2.1.0 | v2.2.0 | Speedup | Notes |
|---|---|---:|---:|---:|---:|---|
| `mlx_ops` | FULL | 93 | 104.9 s | 8.95 s | **11.7x** | `mlx#4772` caught, 0 FP |
| `torch_mps` | FULL | 114 | 18.0 s | 2.29 s | **7.9x** | 0 FP |
| `llama_ops` | FULL | 126 | 189.9 s | 37.9 s | **5.0x** | 0 FP |
| `llama_gemm_fa2` | `--diffexec` | 12 | 24.2 s | 6.18 s | **3.9x** | 0 FP |
| `mlx_corpus_sdpa` | `--quick` | 2,249 | 64.4 s | 17.8 s | **3.6x** | 0 FP |

## Scope & limitations

| Area | Details |
|---|---|
| Lean core & TCB | `399` `.lean` files (`152,607` lines, with `359` files / `139,787` lines in `lean/AIRLean/` and `244` files / `90,523` lines reachable from `AirleanBin`), `0` `sorry`, and `0` `partial def` in `lean/AIRLean/` (`6` in `lean/Cmd/`). `StatementsAudit.lean` verifies **`60` headline soundness contracts** (locked in `docs/audit/statements.toml`), `56` `Trust.citedTheorems`, `27,786` core theorems, `17,108` user theorems, and `1,166` `Cmd` constants. `AxiomAudit.lean` checks **`1,427` axiom-audited theorems** (including helper lemmas) and `75,089` constants against the 3 standard axioms. The untrusted TCB covers `airlean/interpose/` (`9` `.m` units + `internal.h`, `18,971` lines), `lean/ffi/metal_host.m` (`5,746` lines), Apple's Metal compiler/driver, AIR parser, `EvalDriver.runTg`, and hardware probes ([docs/lean.md](docs/lean.md)). |
| Hardware profiles | `8` profiles in `lean/profiles/*.json` (4 full on M4 Pro, M5 Pro, M6, and 4 partial on M1, M2). Other chips/builds cap measured rules at `SUSPECT` while spec rules stay `DEFINITE`/`CONFIRMED` ([docs/compat.md](docs/compat.md)). |
| `2.x` stability | CLI flags, exit codes `0`-`4`, `findings-v1`, active `docs/schema/*-v1.json`, `2.x` recordings, Python SDK, `pytest --airlean*`, and `mtlrec_*` C exports stay backward-compatible across `2.x` ([docs/compat.md](docs/compat.md)). |
| Limits | Checks recorded shapes (fuzzer explores unseen shapes). Apple MPS/MPSGraph gets GPU replay only (`SUSPECT`). Render, mesh, Metal 4, and expanded CPU render-ICB/bindless launches run Stage A/B and spec hazards, while tile (`imageblock`), `[[visible]]` VFT, and linked `[[intersection]]` IFT bodies run Stage B and spec hazards (Stage A skips tile and linked-function/function-table launches). Texture `sample()` filtering and custom ray-tracing user payloads stay conservative `Lvl.apx` (with M4 Pro hardware precision documented in [docs/apple-gpu.md](docs/apple-gpu.md)). Standalone `airlean kernel` marks synthetic zero-filled buffers `generated` (tainted) so data-dependent faults stay `SUSPECT` while explicit buffer sizes, stack `alloca` OOB, and unconditional `threadgroup` races stay `DEFINITE`. `--diffexec` is opt-in (optional `--diffexec-max` cap). |

## Documentation & license

[Usage](docs/usage.md) · [Examples](docs/examples/README.md) · [Analyses](docs/analyses.md) · [Architecture](docs/architecture.md) · [Lean proofs](docs/lean.md) · [Apple GPU](docs/apple-gpu.md) · [Compatibility](docs/compat.md) · [Bugs](docs/bugs.md) · [Developer](docs/developer.md) · [Contributing](.github/CONTRIBUTING.md) · [Security](.github/SECURITY.md)

Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Initial design drew ideas from TensorLean (no TensorLean code included). Apple, Metal, and macOS are trademarks of Apple Inc. PyTorch is a trademark of The Linux Foundation. Lean is a trademark of Lean FRO, LLC. Not affiliated with or endorsed by Apple Inc., the MLX project, the PyTorch Foundation, or Lean FRO.
