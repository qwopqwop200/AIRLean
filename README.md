<p align="center">
  <img alt="AIRLean — bug finder in Lean 4" src="docs/assets/airlean-banner.svg" width="720">
</p>

<p align="center">
  <a href="https://pypi.org/project/airlean/"><img alt="PyPI" src="https://img.shields.io/pypi/v/airlean.svg"></a>
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/lean.yml"><img alt="Lean" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/lean.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
  <img alt="Platform: macOS Apple Silicon" src="https://img.shields.io/badge/platform-macOS%20%C2%B7%20Apple%20Silicon-black.svg">
  <img alt="Python 3.11+" src="https://img.shields.io/badge/python-3.11%2B-blue.svg">
</p>

<p align="center">
  <strong>Catch silent Apple Metal GPU bugs that Shader Validation misses</strong> — missing barriers, thread-local <code>alloca</code> OOB, intra-threadgroup races, inactive SIMD lane reads, and cross-chip drift across MLX, PyTorch MPS, <code>llama.cpp</code>, and general Metal workloads (compute, graphics/mesh, raytracing, video, WebGPU AIR, Metal 4).<br>
  <a href="#quick-start">Quick start</a> ·
  <a href="#what-shader-validation-misses">Why AIRLean</a> ·
  <a href="#bugs-found">Bugs found</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#usage">Usage</a> ·
  <a href="#scope--limitations">Limitations</a> ·
  <a href="docs/README.md">Docs</a>
</p>

---

Apple's Metal Shader Validation checks whole-buffer bounds, but stays quiet when a missing `threadgroup_barrier` corrupts 20% of output rows, a private `alloca` overflows, or an inactive SIMD lane leaks garbage on odd prompt/batch sizes.

**AIRLean** hooks unmodified Python, C++, or Swift runs (`DYLD_INSERT_LIBRARIES`), replays dispatches on the real GPU, and executes the compiled Metal AIR in a Lean 4 evaluator. Only findings accepted by Lean 4 deciders reach `CONFIRMED` or `DEFINITE`; everything uncertain stays `SUSPECT` (`0` false positives across 28 judged fixed-twin controls, 2 Apple-MPS-only cases `not-analysed`).

```bash
pip install airlean        # macOS arm64 wheel bundles Lean + CaDiCaL (no elan needed)
airlean demo               # catches a planted Metal OOB with GPU + Lean witness
airlean check my_model.py  # records & checks any MLX / PyTorch MPS / llama.cpp run
```

<sub>Requires Apple Silicon, macOS 15+, Xcode's Metal toolchain, and a non-SIP Python 3.11+ (uv, Homebrew, or conda).</sub>

<!-- pypi-img: AIRLean demo — Metal GPU replay and Lean 4 AIR evaluator catching an out-of-bounds read | docs/assets/airlean-demo-promo.gif | 780 -->

https://github.com/user-attachments/assets/a3d786cb-1d70-4104-8e31-624e3a3e94ce

<!-- /pypi-img -->

## What Shader Validation misses

| Bug class | Metal Shader Validation | AIRLean |
|---|---|---|
| Device / constant buffer OOB, whole-threadgroup OOB | Catches | Stage A (`CONFIRMED`) + Stage B exact thread & AIR line witness (`DEFINITE`) |
| Missing `threadgroup_barrier`, intra-kernel races | Misses | Stage B Lean evaluator + witness replay (`DEFINITE`, e.g. [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010)) |
| Thread-local `alloca` OOB & per-variable threadgroup OOB | Misses | Stage B Lean evaluator (`DEFINITE`, e.g. [mlx#4772](https://github.com/ml-explore/mlx/pull/4772)) |
| Inactive SIMD lane reads (`simd_shuffle*`, emulated 64-bit) | Misses | Stage B Lean evaluator (`DEFINITE`, e.g. [pytorch#207536](https://github.com/pytorch/pytorch/pull/207536)) |
| Float-CAS signed-zero / subnormal update drops | Misses | Static AIR lint (`DEFINITE`) + fuzzer (`CONFIRMED`, e.g. [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890)) |
| Cross-chip drift & weak-memory litmus (M1/M2 48 KiB vs M4–M6 64 KiB, M5 NAX, M6 non-FTZ) | Misses | Per-chip profiles, `--target-profile`, `--diffexec`, and `hw-litmus` ([docs/apple-gpu.md](docs/apple-gpu.md)) |
| Whole-archive `.metallib`, WebGPU robustness, constant-time, and host ABI skew | Misses | Compiled Lean 4 `airlean-bin wavecheck` (`metallib-audit`, `webgpu-gate`, `const-time`, `kernel --abi-schema`) |

## Quick start

**Prerequisites:** Apple Silicon Mac on **macOS 15+** with Xcode's Metal toolchain and a non-system Python 3.11+ (uv, Homebrew, or conda — `/usr/bin/python3` is SIP-protected). The `macosx_15_0_arm64` PyPI wheel bundles prebuilt `airlean-bin` and CaDiCaL — **no `elan` or Lean build required**.

```bash
# 1. Install the Metal toolchain (skip if `xcrun metal --version` already works)
xcodebuild -downloadComponent MetalToolchain

# 2. Install the prebuilt wheel from PyPI (no elan / Lean build needed)
uv venv --python 3.12 .venv && source .venv/bin/activate
uv pip install airlean mlx       # or `pip install airlean`; add `torch` for PyTorch programs

# 3. Verify your host and run the guided demo
airlean doctor --probes
airlean demo
```

<details>
<summary><strong>Install from source (contributors / development)</strong></summary>

Requires [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The first `airlean setup --lean` compiles `airlean-bin` and the Lean 4 proof library (~1.5 GB in `lean/.lake`; see [docs/lean.md](docs/lean.md)).

```bash
git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean
uv venv --python 3.12 .venv && source .venv/bin/activate
uv pip install -e ".[test]" mlx
airlean setup --lean
```

</details>

`airlean doctor --probes` finishes with `all checks passed` on a tested build (or `0 failed, 1 warning(s)` with a `tested build` note on other Apple Silicon chips/OS builds; see [troubleshooting](docs/usage.md#troubleshooting)).

`airlean demo` runs [examples/mlx_oob.py](examples/mlx_oob.py) (falling back to PyTorch or a bundled Metal kernel), whose last thread reads one element past `inp`, and exits `1`:

```text
[CONFIRMED] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9): GPU shader validation: invalid load at device/constant offset 16384 [seq 1, id ...]
  python: evaluated at examples/mlx_oob.py:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
  next: airlean export <recording> --fingerprint ...
[DEFINITE] oob-read in custom_kernel_diff_float_float [your kernel (mx.fast.metal_kernel)] (examples/mlx_oob.py:9, AIR line 12) thread (255, 0, 0) of threadgroup (15, 0, 0): read of 4 bytes at offset 16384 of buffer(0) 'inp', size 16384 (neighbour fill: the GPU read those bytes past the buffer) [DEFINITE: preview checker; CONFIRMED with --preview] [seq 1, id ...]
  python: evaluated at examples/mlx_oob.py:16 (mx.eval)
  what to do: bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups
  next: airlean explain <recording> --fingerprint ...
coverage: 2 launches recorded
  every threadgroup analysed with exact inputs: 2
  inter-dispatch: checked
  GPU validation: ran; self-check passed
```

`[CONFIRMED]` comes from Metal shader validation on GPU replay; `[DEFINITE]` comes from the Lean 4 AIR evaluator pinpointing the thread, source line, and AIR line (`neighbour fill` stays gated as a preview promotion rule without `--preview`).

## How it works

```mermaid
flowchart LR
    P["Unmodified Program"] --> R["DYLD Metal Recorder"]
    R --> A["Stage A: Real GPU Replay"]
    R --> B["Stage B: Lean 4 AIR Evaluator"]
    A --> V["Lean 4 Verdict Deciders"]
    B --> V
    V --> O["CONFIRMED / DEFINITE + Coverage"]
```

- **Stage A — Real GPU replay:** runs compute, offscreen render (vertex/fragment/mesh/object), hardware ray-tracing, and GPU-written ICB launches under Metal's shader validation layer (catching OOB memory accesses, stack overflows, and tensor-alignment faults) and repeats launches with identical inputs (catching nondeterministic races).
- **Stage B — Lean 4 AIR evaluator:** interprets Apple's compiled LLVM IR from the shipped library to catch undefined behaviour shader validation cannot see — thread-local `alloca` OOB, missing-barrier and fence/ordered-atomic races (`Check/SyncRace.lean`), uninitialised reads, integer overflow, barrier divergence, Metal 4 tensor ops, visible function tables, and conservative taint models for graphics/ray-tracing built-ins.
- **Additional checkers (`airlean-bin wavecheck` & friends):** Stage C (`--symbolic` all-threads SAT check), Stage D (`--diffexec` GPU-vs-interpreter differential execution), launch/portability checks (`--target-profile`, per-axis grids ≥ 2<sup>32</sup>, threadgroup limits, inter-dispatch/Metal 4/bindless/API hazards), whole-archive `.metallib` audits (`metallib-audit`), determinism/WebGPU/constant-time checks (`verify-det`, `webgpu-gate`, `const-time`), hardware weak-memory litmus tests (`hw-litmus`), and an API-level differential fuzzer against float64 references all feed compiled Lean 4 deciders.

### Verdict tiers

Only a Lean 4 decider can promote a finding to `CONFIRMED` or `DEFINITE` ([docs/findings.md](docs/findings.md)).

| Tier | Meaning | Printed by default |
|---|---|---|
| `CONFIRMED` | Observed on the real GPU (shader-validation error, nondeterministic output, or reference mismatch) | Yes |
| `DEFINITE` | Lean AIR evaluator shows a concrete faulty execution on real inputs with no guessed values on the path; or a Lean-checked rule-based finding (static lint, launch-limit, symbolic, or inter-dispatch/API rule) | Yes |
| `SUSPECT` | Depends on guessed data, unvalidated hardware assumptions, or a pattern that may be harmless | Only with `--all` |

## Bugs found

- **49 public bugs** across 6 libraries in [BUGS.md](BUGS.md) — **8** unreported or still open upstream when found ([Section A](BUGS.md#a-found-by-airlean-unreported-or-still-open-upstream-when-found)) and **41** already-reported bugs re-found without bug-specific rules for validation ([Section B](BUGS.md#b-known-upstream-bugs-re-found-without-bug-specific-rules-tool-validation)); **35** are fixed upstream (counting `B-torch200736`, where `expm1` remains xfailed in `#200952`), and **14** are open, closed unmerged, closed stale, or xfail markers — plus a merged `IQ2_K` threadgroup memory allocation fix in [ik_llama.cpp#3265](https://github.com/ikawrakow/ik_llama.cpp/pull/3265) outside `BUGS.md`.
- **0 `CONFIRMED`/`DEFINITE` false positives** on the benchmark's **30 control cases** (fixed twins of detected bugs; 28 judged `clean`, 2 `not-analysed`; rule-of-three 95% upper bound `3/28 = 10.7%`; 42 of 49 rows have benchmark cases, measuring regression re-detection rather than blind recall; [docs/benchmark.md](docs/benchmark.md#summary)). [Section C](BUGS.md#c-false-positives-and-soundness-fixes-kept-as-regressions) tracks **61** regression rules (removed false positives plus 5 soundness fixes).

| Library | Representative bug | Found by (tier) | Upstream |
|---|---|---|---|
| **PyTorch** (MPS) ★ | `scatter_reduce` / `index_reduce` float-CAS drops updates on signed zero & subnormals | `fuzz` (`CONFIRMED`), `lint` (`DEFINITE`) | [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890) (fixed on main) |
| **MLX** ★ | nvfp4 `quantized_matmul` / `gather_qmm` column OOB read in partial 32-wide tiles | `gpu` (`CONFIRMED`) | [mlx#5107](https://github.com/ml-explore/mlx/pull/5107) (PR, closed unmerged) |
| **mlx-lm** | Fused `kl_div_loss` / `js_div_loss` missing barrier corrupts 17–25% of rows | `sem` race (`DEFINITE`) | [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010) (fixed on main) |
| **llama.cpp / ggml** | Metal `SOLVE_TRI` exceeds 64 KiB threadgroup memory (`inf`/`NaN` outputs) | `launch-limit` (`DEFINITE`) | [llama.cpp#32621](https://github.com/ggml-org/llama.cpp/issues/32621) (reported) |
| **candle** | K-quant `mul_mv` (`q5_K`, `q6_K`) reads past `src0` | `gpu` (`CONFIRMED`) | [candle#3863](https://github.com/huggingface/candle/issues/3863) (reported; PR #3880) |
| **tinygrad** | In-place padded shift scheduled with intra-kernel race | `sem` race (`DEFINITE`) | fixed on main (verified on [840de9f](https://github.com/tinygrad/tinygrad/commit/840de9f)) |

<sub>★ Unreported or still open upstream when found (8 total in Section A), alongside kernel catches such as `mx.fast.layer_norm` thread-local OOB ([mlx#4772](https://github.com/ml-explore/mlx/pull/4772)), multi-block sort races ([mlx#4807](https://github.com/ml-explore/mlx/pull/4807)), and PyTorch `_weight_int8pack_mm` missing barriers ([pytorch#207900](https://github.com/pytorch/pytorch/pull/207900)). Fixed/patched entries were re-run with the fix to confirm the finding disappears, and entries with visible symptoms (or shader-validation repros for silent UB) were reproduced through the library's public API in a fresh process.</sub>

<details>
<summary><strong>Reproduce a known MLX 0.32.4 bug (<code>ml-explore/mlx#4772</code>)</strong></summary>

With `mlx==0.32.4` installed, a one-line `layer_norm` call reproduces a thread-local `alloca` out-of-bounds write that Metal's own shader validation cannot see:

```bash
airlean check -c "import mlx.core as mx; x = mx.random.normal((4, 16)); mx.eval(mx.fast.layer_norm(x, mx.ones((16,)), mx.zeros((16,)), 1e-5))"
```

```text
[DEFINITE] oob-write in layer_normfloat32 [library mlx 0.32.4] (AIR line 118) thread (3, 0, 0) of threadgroup (0, 0, 0): write of 4 bytes at offset -32 of alloca %13 ([8 x float]) in layer_normfloat32, size 32 [seq ..., id ...]
  known bug: mlx#4772 (layer_norm fill loop writes past a thread-local array; ml-explore/mlx#4772)
  python: evaluated at <string>:1 (mx.eval)
  what to do: a bug in mlx 0.32.4, not in your code: upgrade it, or report it upstream (docs/findings.md#what-to-do-with-a-finding)
coverage: 13 launches recorded
  every threadgroup analysed with exact inputs: 11
  same kernel, shape and arguments as an analysed launch, its data not checked: 2; MTLREC_DEDUPE_N=0 snapshots every launch
  inter-dispatch: checked
  GPU validation: ran; self-check passed
```

On MLX 0.32.5+, the same command prints `no findings in 11 of 13 launches` and exits `0`.

</details>

## Usage

Passing a `.py` script automatically uses the active non-SIP Python interpreter; pass `-- .venv/bin/python ...` to select another interpreter or a compiled binary (never `/usr/bin/python3`). See the [2-minute walkthrough](docs/usage.md#2-minute-walkthrough) for a complete bug-to-fix session.

```bash
# Record and analyse in one command (`.py` scripts auto-wrap with the active non-SIP Python)
airlean check my_training_step.py
airlean check --report report.md -- python -m my_package.train

# Or record once and analyse separately / repeatedly
airlean record run.jsonl my_script.py
airlean analyze run.jsonl --report report.md

# Scaffold `.airlean.toml` (and optional GitHub Actions CI) or watch a `.metal` shader live
airlean init --ci
airlean kernel shader.metal --kernel my_kernel --grid 1024 --threadgroup 256 --watch
```

- **Custom kernels:** check `mx.fast.metal_kernel`, `torch.mps.compile_shader`, or standalone `.metal` files (including `--watch` live re-checks) ([docs/custom-kernels.md](docs/custom-kernels.md)).
- **Python API &amp; pytest:** use `airlean.check(fn, ...)`, `with airlean.capture():`, or `pytest --airlean` ([docs/api.md](docs/api.md)).
- **GitHub Action &amp; Xcode:** scaffold `.airlean.toml` and CI with `airlean init --ci`, run AIRLean in CI with the in-repo composite [`action.yml`](action.yml) ([docs/ci.md](docs/ci.md)) or [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) ([docs/usage.md#github-action](docs/usage.md#github-action)), or emit native Xcode Issue Navigator diagnostics with `--format xcode` ([docs/xcode.md](docs/xcode.md)).
- **Exit codes & outputs:** `0` no finding at `--fail-on` tiers (check the coverage block), `1` finding, `2` usage error, `3` untrusted run, `4` tool/Lean error ([docs/usage.md#exit-codes](docs/usage.md#exit-codes)). Artifacts go under `out/` in a checkout or `~/.cache/airlean` for wheel installs ([docs/usage.md#output-directory](docs/usage.md#output-directory)); list them with `airlean clean` (add `--yes` to delete).

<details>
<summary><strong>All CLI commands</strong> (run <code>airlean --help</code> or see <code>docs/usage.md</code>)</summary>

| Command | Purpose |
|---|---|
| `airlean check` | Record a program (`.py` scripts auto-wrap with non-SIP Python) and run the full analysis pipeline in one step (supports `--target-profile`) |
| `airlean record` / `analyze` (alias: `analyse`) | Record launches to `.jsonl` and analyse them separately or repeatedly (supports `--target-profile`) |
| `airlean kernel` | Analyse a single kernel from a `.metal`/`.metallib` file without a host program (supports `--auto`, `--abi-schema`, `--tg-sweep`, `--watch`, `--spec`, `--batch`, `--msl-matrix`) |
| `airlean metallib-audit` | Whole-archive `.metallib` container/HASH integrity and static AIR lint audit across all 9 shader kinds via `airlean-bin wavecheck` |
| `airlean hw-litmus` | Generate and run Apple Silicon Metal weak-memory litmus tests (MP, SB, LB, IRIW, CoRR, WRC, RWC) or evaluate saved histograms against `HwProfiles` |
| `airlean init` | Detect project type and generate `.airlean.toml` (and optional `.github/workflows/airlean.yml` with `--ci`) |
| `airlean prove` | Prove a kernel meets a specification within its model bounds, or refute it ([docs/analyses.md#prove-mode](docs/analyses.md#prove-mode-airlean-prove)) |
| `airlean verify-opt` | Lean-decided verification oracle for kernel optimization loops (lint, Stage B safety, concrete diff, `--cpu-ref`, `--dual-ad`, `--trace`, `--fp-cert`, formal equivalence, structured `repair_hints`) |
| `airlean verify-det` | Verify bit-exact DRF (`--mode strict`) or bounded-drift float-atomic (`--mode bounded`) kernel determinism |
| `airlean webgpu-gate` | WebGPU / Vulkan (Naga/Tint) translated-AIR robustness, guard, step-budget, and spin-deadlock admission gate |
| `airlean const-time` | Constant-time secret non-interference check (static taint leads + two-run relational witnesses) |
| `airlean air-reduce` | Minimize an AIR `.ll` kernel around `--target-line N` via Lean backward slicing and dead-code elimination |
| `airlean check-batch-invariant` | Check batch-size invariance (PSO switch, threadgroup, non-linear grid scaling) across `B=1` and `B=K` recordings |
| `airlean explain` | Step through a finding's witness thread instruction by instruction |
| `airlean nan-origin` | Pinpoint the first launch that produced a `NaN` or `Inf` |
| `airlean export` / `report-fp` | Package a single launch into a self-contained repro or redacted false-positive bundle |
| `airlean verify` | Re-check exported witness certificates in Lean 4 |
| `airlean report` | Convert findings into SARIF, JUnit XML, Markdown, HTML, GitHub annotations, Xcode diagnostics, or suppression TOML |
| `airlean diff` | Compare two saved findings JSON documents (added, resolved, tier/coverage deltas) |
| `airlean merge` / `stream` | Merge `--shard K/N` reports or incrementally analyse rotated recording segments |
| `airlean rec` | Inspect, validate, rotate, pack (with weight redaction), or unpack recordings |
| `airlean perf` | Report non-tiered performance facts (GPU timing, dead/no-op writes, SIMD access patterns, pipeline occupancy, SIMD lane utilization, `perf diff`) |
| `airlean osv` | Export public known bugs in OSV 1.6.0 format or check installed library versions offline |
| `airlean diagnose` | Run non-tiered operational diagnostics (GPU timeouts, buffer growth, selection drift, utilization) |
| `airlean setup` / `doctor` / `demo` / `env` | Build the recorder / `airlean-bin` (`--lean`) / toolchain setup, check host/probes, run the guided demo, or print shell exports to record commands |
| `airlean selftest` | Run AIRLean's own known-bug and control cases on this machine |
| `airlean clean` / `completion` | List/remove artifacts in the output directory (`out/` or `~/.cache/airlean`) or emit bash/zsh/fish shell completions |
| `airlean lint-report` / `verify-receipt` / `metal-info` / `wavecheck` | Native CLI utilities: lint Markdown reports against `findings-v1`, verify `verify-opt` receipts, query `airlean-metal-host` GPU info, or invoke Wave 1–9 Lean ops directly |

</details>

## Overhead

Representative local `airlean check --keep` timings (median of 3 warm-cache runs including interpreter startup on an idle **Apple M4 Pro**, 14-core CPU, 48 GB, **macOS 27.2 (26B123)**; not committed CI artifacts) across three representative Metal workloads:

| Workload | Dispatches | Plain run | `airlean record` | `airlean check` | Recording on disk |
|---|---:|---:|---:|---:|---:|
| MLX 0.32.5: tiny Llama-style model, 4-bit weights, 8 tokens | 495 | 0.26 s | 0.60 s | 24 s | 13 MB |
| PyTorch 2.15.0 MPS: small CNN, batch of 4 | 23 | 0.78 s | 1.6 s | 6.1 s | 136 MB |
| llama.cpp b13115 `llama-completion`: stories15M q4_0, 4 tokens | 438 (12 snapshotted)\* | 3.9 s | 6.0 s | 174 s\* | 1.3 GB |

<sub>\* Hit the default `1 GiB` snapshot payload budget (`AIRLEAN_RECORD_MAX_BYTES`) early, so 426 of 438 dispatches were analysed without buffer snapshots (`tests/golden/ledger.json` groups the same `438` dispatches into `190` deduplicated launches, and the `1.3 GB` disk size includes recording metadata and AIR libraries beyond the snapshot payload budget). Raise `AIRLEAN_RECORD_MAX_BYTES` for full snapshots on larger models.</sub>

## Scope & limitations

- **Lean proofs vs. trust base:** `airlean-bin` ships 22 compiled Lean 4 subcommands (all 22 in `airlean.lean.exe.EXES` / `PROD_SUBCMDS`, including `cli`, `nativecli`, `wavecheck` hosting 57 compiled persistent JSON-RPC ops at ~0.1 ms warm latency, and 6 Core Engine subcommands, with 8 subcommands writing verdict seals; ~31.3 MB stripped in the macOS arm64 wheel) with `0` `sorry` and `0` `partial def` declarations under `lean/AIRLean/`. Across `483` `.lean` files (`442` under `lean/AIRLean/`), `lean/AxiomAudit.lean` audits `2,082` listed theorems and `105,405` library constants against only `propext`, `Classical.choice`, and `Quot.sound`, `lean/StatementsAudit.lean` audits `77` headline `Prop` contracts, `57` `Trust.citedTheorems`, `43,371` core theorems, `1,786` `Cmd` constants, `TrustedClosure`, and 6 Lean 4 codegen-hook extensions, and CI re-checks compiled environments with `lake env leanchecker`. The proofs cover the Lean models, not the whole tool end to end: the DYLD recorder (`interpose.m`), the standalone ObjC host (`lean/ffi/metal_host.m`), Apple's closed Metal compiler/driver/GPU, the AIR parser, Python/C glue, concrete `EvalDriver.runTg` execution, and empirical hardware probes remain in the trust base ([docs/lean.md](docs/lean.md)).
- **Hardware profiles:** hardware-measured rules and bit-exact GPU agreement are gated per build by 8 committed profiles in `airlean/hw/profiles/*.json` — 4 full (9/9 rules + math tables) profiles on **Apple M4 Pro** (`Apple9`, FTZ, macOS 27.2), **Apple M5 Pro** (`Apple10`, FTZ + NAX, macOS 27.3 builds `26c62` and `26c91`), and **Apple M6** (`Apple11`, non-FTZ + NAX, macOS 27.2), plus 4 partial (7/9 rules + `AIRLMT02` math tables, 48 KiB threadgroup cliff) profiles on **Apple M1** and **Apple M2** on both **macOS 26.7 (25G342)** and **macOS 27.2 (26B131)**. For unverified rules or other Apple Silicon chips (M3) and macOS builds, `hwGate` caps measured rules at `SUSPECT` while specification-only rules remain `DEFINITE`/`CONFIRMED`. **Have an M3, M5, or M6 Mac?** Contribute a hardware validation report via `airlean doctor --probes` and `airlean selftest --share` ([docs/compat.md](docs/compat.md#contributing-hardware-profiles-and-nax-layouts)).
- **1.x stability:** CLI commands/flags, exit codes (`0`–`4`), `findings-v1` and frozen `docs/schema/*-v1.json` outputs, recording format `2.x` readability, the Python API, `pytest --airlean*`, and public `mtlrec_*` C exports stay backward-compatible across `1.x` ([docs/compat.md#stability](docs/compat.md#stability)). Other JSON outputs (`perf`, `prove --json`, `--witness`) are provisional, verdicts are not frozen, and the 14 `--preview` checkers stay capped at `SUSPECT` (or at their prior tier for promotion-only rules like `neighbour-fill`) by default until graduated.
- **Recorded executions & framework boundaries:** findings apply to the shapes and launch configs that ran (the differential fuzzer explores unseen shapes). Apple MPS/MPSGraph kernels get GPU replay only and stay `SUSPECT` (`--live-validation` and `--apple-air` expand coverage); Metal 4 `matmul2d`/`convolution2d` tensor ops (plus slices and element pointers) have graduated out of `--preview` while unmeasured layouts/forms remain `SUSPECT` or not analysed; graphics render draws and ray-tracing launches replay in Stage A with conservative `Lvl.apx` taint modelling in Stage B; buffer-backed 2D textures replay with exact inputs while standalone textures (`1D`/`2D`/`3D`/`Cube`/`Array`/`Depth`) replay zero-initialized; `--no-torch-mode` disables PyTorch `TorchDispatchMode`; numeric fuzzer tolerances loosen on larger `f16`/`bf16` inputs ([docs/findings.md](docs/findings.md#tolerances-of-the-numeric-oracles)); driver compiler differential execution (`--diffexec`) samples 4 launches by default (up to 50, `--no-diffexec` disables it).

## Documentation

Full index in [docs/README.md](docs/README.md).

| Page | Covers |
|---|---|
| [docs/usage.md](docs/usage.md) & [docs/custom-kernels.md](docs/custom-kernels.md) | 2-minute walkthrough, CLI options, CI, `out/`, troubleshooting, and custom Metal kernels |
| [docs/findings.md](docs/findings.md) & [docs/usage.md#exit-codes](docs/usage.md#exit-codes) | Finding tiers, false-positive rules, and exit-status contracts |
| [docs/api.md](docs/api.md) & [docs/analyses.md#prove-mode](docs/analyses.md#prove-mode-airlean-prove) | Python API, `pytest --airlean`, and specification proofs (`airlean prove`) |
| [docs/architecture.md](docs/architecture.md) & [docs/lean.md](docs/lean.md) | Pipeline architecture, trust base, and Lean 4 proofs |
| [docs/benchmark.md](docs/benchmark.md) | Benchmarks, validation, reproduction levels, and library kernel coverage |
| [docs/compat.md](docs/compat.md) | Tested hardware/OS/library matrix, community profile/NAX contributions, and stability rules |
| [docs/ci.md](docs/ci.md) & [docs/xcode.md](docs/xcode.md) | GitHub Action (`action.yml`) and Xcode Issue Navigator integration |
| [BUGS.md](BUGS.md), [CHANGELOG.md](CHANGELOG.md) & [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases) | 49-bug ledger, changelog, and release/verdict history |

## Related work

AIRLean was inspired by [TensorLean](https://github.com/TensorLean/TensorLean) and sits alongside Lean-based GPU verifiers and GPU sanitizers:

| Project | Approach | Difference from AIRLean |
|---|---|---|
| [TensorLean](https://github.com/TensorLean/TensorLean) ([arXiv 2612.05654](https://arxiv.org/abs/2612.05654)) | PTX semantics in Lean + SMT; proves kernels race-free, terminating, and correct against a spec | Static and spec-driven, NVIDIA; AIRLean needs no spec and checks recorded launches |
| [lean_kernel_verify](https://github.com/facebookresearch/lean_kernel_verify) | Translates PTX to a small IR; Lean decides verdicts on concrete inputs from case files | Closest design; NVIDIA Triton/CuTe, hand-written case files, no GPU replay |
| [tx-verify](https://github.com/mlc-ai/tx-verify) | Lean model of PTX with per-kernel assumptions | Static, NVIDIA |
| [fencepost](https://github.com/jacksonking109/fencepost) | Injected Metal library checking races between encoders on untracked resources | Metal, but inter-encoder ordering only; does not inspect kernel internals |
| [Oclgrind](https://github.com/jrprice/Oclgrind), [GPUVerify](https://github.com/mc-imperial/gpuverify), [Faial](https://gitlab.com/umb-svl/faial), compute-sanitizer | Interpreters, static verifiers, and sanitizers for OpenCL/CUDA | Other platforms; no Lean verdicts |

## Contributing & license

Contributions, bug reports, and false-positive reports are welcome — see [CONTRIBUTING.md](.github/CONTRIBUTING.md) (include `airlean --version` in bug reports). For security issues or unreported upstream library bugs, follow [SECURITY.md](.github/SECURITY.md).

Licensed under Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). The initial design borrowed ideas from TensorLean; no TensorLean code is included. Apple, Metal, and macOS are trademarks of Apple Inc.; PyTorch is a trademark of The Linux Foundation; Lean is a trademark of Lean FRO, LLC. This project is not affiliated with or endorsed by Apple Inc., the MLX project, the PyTorch Foundation, or Lean FRO.
