<p align="center">
  <img alt="AIRLean — bug finder in Lean 4" src="docs/assets/airlean-banner.svg" width="720">
</p>

<p align="center">
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/qwopqwop200/AIRLean/actions/workflows/lean.yml"><img alt="Lean" src="https://github.com/qwopqwop200/AIRLean/actions/workflows/lean.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
  <img alt="Platform: macOS Apple Silicon" src="https://img.shields.io/badge/platform-macOS%20%C2%B7%20Apple%20Silicon-black.svg">
  <img alt="Python 3.11+" src="https://img.shields.io/badge/python-3.11%2B-blue.svg">
</p>

# AIRLean

**AIRLean is a bug finder for Apple Metal GPU compute kernels** — MLX, PyTorch MPS,
llama.cpp/ggml, custom Metal shaders, and any other program that dispatches Metal compute work —
where `CONFIRMED` and `DEFINITE` verdicts must pass Lean 4 verdict deciders.

It runs your program unchanged, records every GPU kernel launch with its real inputs, and replays
each launch both **on the real GPU** and **in a Lean 4 evaluator of the compiled AIR**.

- **Lean-checked verdicts:** Every `CONFIRMED` and `DEFINITE` verdict is decided and sealed by
  AIRLean's Lean 4 deciders (12 runtime subcommands in `airlean-bin`, 8 writing verdict seals).
  Theorems about the underlying Lean models and guard predicates — not end-to-end hardware,
  Python/C glue, or concrete `EvalDriver.runTg` execution — use zero `sorry` and only `propext`,
  `Classical.choice`, and `Quot.sound` (see [docs/lean.md](docs/lean.md) for what is proved vs.
  tested).
- **Explicit trust boundary:** The recorder, Metal compiler, AIR parser, and hardware measurements
  remain part of the empirical trust base. Hardware-measured rules and bit-exact GPU agreement are
  gated by declarative profiles under `airlean/hw/profiles/*.json` (currently **Apple M4 Pro /
  macOS 27.2 (26B123)**; contributors can submit full or partial profiles via
  `scripts/hw_profile.py --write`, see [docs/compat.md](docs/compat.md)). On untested Apple Silicon
  chips or macOS builds, `hwGate` caps findings resting on hardware-measured rules or models at
  `SUSPECT`, and no launch is ever skipped silently.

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

<sub>Additional stages feed into the same Lean verdict deciders: Stage C (`--symbolic` all-threads SAT check), Stage D (`--diffexec` GPU-vs-interpreter differential execution), inter-dispatch hazard/API ordering checks, and the API-level differential fuzzer.</sub>

1. **Real GPU replay (Stage A):** runs under Metal's shader validation layer (catching OOB memory
   accesses) and repeats launches with identical inputs (catching nondeterministic races).
2. **Lean 4 AIR evaluator (Stage B):** interprets Apple's compiled LLVM IR from the shipped library
   to catch undefined behaviour the validation layer cannot see — thread-local `alloca` OOB,
   missing-barrier races, uninitialised reads, integer overflow, and barrier divergence.

On top of replay, AIRLean runs launch checks (grids > 2<sup>32</sup> threads, threadgroup memory
limits, inter-dispatch hazards) and an API-level differential fuzzer against float64 references.
Findings no Lean checker confirms stay `SUSPECT`; unanalysed launches are counted explicitly in
the coverage block.

## What it has found

[BUGS.md](BUGS.md) tracks 49 public bugs across 6 libraries — 8 unreported or still open upstream
when found (Section A) and 41 already-reported bugs re-found for validation (Section B); 35 are
fixed upstream (counting `B-torch200736`, where `expm1` remains xfailed in `#200952`), and 14 are
open, closed unmerged, closed stale, or xfail test markers. On the benchmark's 30 control cases
(fixed twins of detected bugs; 28 judged `clean`, 2 `not-analysed`; 42 of 49 rows have benchmark
cases, measuring regression re-detection rather than blind recall), AIRLean reported 0
`CONFIRMED`/`DEFINITE` false positives (rule-of-three 95% upper bound: 3/28 = 10.7% per control
case; [docs/benchmark.md](docs/benchmark.md#summary)). Section C logs 61 regression rules — mostly
removed false positives plus 5 soundness fixes
([BUGS.md](BUGS.md#c-false-positives-and-soundness-fixes-kept-as-regressions)).

| Library | Representative bug | Found by (tier) | Upstream |
|---|---|---|---|
| **PyTorch** (MPS) ★ | `scatter_reduce` / `index_reduce` float-CAS drops updates on signed zero & subnormals | `fuzz` (`CONFIRMED`), `lint` (`DEFINITE`) | [pytorch#202890](https://github.com/pytorch/pytorch/pull/202890) (fixed on main) |
| **MLX** ★ | nvfp4 `quantized_matmul` / `gather_qmm` column OOB read in partial 32-wide tiles | `gpu` (`CONFIRMED`) | [mlx#5107](https://github.com/ml-explore/mlx/pull/5107) (PR, closed unmerged) |
| **mlx-lm** | Fused `kl_div_loss` / `js_div_loss` missing barrier corrupts 17–25% of rows | `sem` race (`DEFINITE`) | [mlx-lm#2010](https://github.com/ml-explore/mlx-lm/pull/2010) (fixed on main) |
| **llama.cpp / ggml** | Metal `SOLVE_TRI` exceeds 64 KiB threadgroup memory (`inf`/`NaN` outputs) | `launch-limit` (`DEFINITE`) | [llama.cpp#32621](https://github.com/ggml-org/llama.cpp/issues/32621) (reported) |
| **candle** | K-quant `mul_mv` (`q5_K`, `q6_K`) reads past `src0` | `gpu` (`CONFIRMED`) | [candle#3863](https://github.com/huggingface/candle/issues/3863) (reported; PR #3880) |
| **tinygrad** | In-place padded shift scheduled with intra-kernel race | `sem` race (`DEFINITE`) | fixed on main (verified on [840de9f](https://github.com/tinygrad/tinygrad/commit/840de9f)) |

<sub>★ Unreported or still open upstream when found (8 total in [BUGS.md section A](BUGS.md#a-found-by-airlean-unreported-or-still-open-upstream-when-found)), alongside kernel catches such as `mx.fast.layer_norm` thread-local OOB ([mlx#4772](https://github.com/ml-explore/mlx/pull/4772)), multi-block sort races ([mlx#4807](https://github.com/ml-explore/mlx/pull/4807)), and PyTorch `_weight_int8pack_mm` missing barriers ([pytorch#207900](https://github.com/pytorch/pytorch/pull/207900)). Full ledger in [BUGS.md](BUGS.md); verification instructions in [docs/benchmark.md](docs/benchmark.md#reproducing-the-results).</sub>

Fixed/patched entries in [BUGS.md](BUGS.md) were re-run with the fix (confirming the finding
disappears), and entries with user-visible symptoms (or shader-validation repros where UB is
silent) were reproduced through the library's public API in a fresh process.

## Quick start

**Requirements:** Apple Silicon Mac running **macOS 15+** with Xcode and Python 3.11+ from
Homebrew, uv, or conda (the system `/usr/bin/python3` is SIP-protected and cannot be recorded).
Hardware validation currently covers **Apple M4 Pro / macOS 27.2 (26B123)** only; other Apple
Silicon chips and macOS builds run at the best-effort `expected` tier with `hwGate` capping
hardware-measured rules at `SUSPECT` ([docs/compat.md](docs/compat.md)). No PyPI release is
published yet — install from a source checkout below (when published, the `macosx_15_0_arm64`
wheel will bundle `airlean-bin` — 12 Lean 4 runtime subcommands with shell shims — and CaDiCaL,
so no elan or Lean install will be needed).

1. **Install the Metal toolchain** (Xcode 26+ downloads it separately; skip if
   `xcrun metal --version` already works):

   ```bash
   xcodebuild -downloadComponent MetalToolchain
   ```

2. **Install AIRLean from a source checkout** (no PyPI release is published yet; needs
   [elan](https://github.com/leanprover/elan), `brew install elan-init`; first
   `airlean setup --lean` builds ~193k lines of Lean across 285 files and uses ~1.4 GB in
   `lean/.lake`; add `torch` if you want to check PyTorch programs):

   ```bash
   git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean
   uv venv --python 3.12 .venv && source .venv/bin/activate
   uv pip install -e . mlx
   airlean setup --lean
   ```

   Once `v1.0.0` is tagged and published to PyPI (via `.github/workflows/release.yml`), wheel
   installs will use `uv pip install airlean` (or `pip install airlean`) with no elan required.

3. **Check your environment:**

   ```bash
   airlean doctor --probes
   ```

   Every check passes with no `fail` lines, ending with `all checks passed` on a tested build (or
   `0 failed, 1 warning(s)` with a `tested build` note on other Apple Silicon chips or macOS
   builds; see [troubleshooting](docs/usage.md#troubleshooting)).

4. **Run the demo** (runs [examples/mlx_oob.py](examples/mlx_oob.py) if MLX is installed, else
   PyTorch or the bundled Metal kernel, whose last thread reads one element past `inp`):

   ```bash
   airlean demo
   ```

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

   `[CONFIRMED]` comes from Metal shader validation on GPU replay (enabled by default); `[DEFINITE]`
   comes from the Lean 4 AIR evaluator pinpointing the exact thread, source line, and AIR line
   (`neighbour fill` stays gated as a preview promotion rule until graduated, so the finding reports
   at `DEFINITE` rather than `CONFIRMED` without `--preview`). The command exits `1`.

## Usage

Always pass a non-system interpreter (e.g., `python` from your activated `.venv`, never
`/usr/bin/python3`):

```bash
airlean check -- python my_training_step.py
airlean check --report report.md -- python -m my_package.train

# Or record once and analyse later / repeatedly:
airlean record run.jsonl -- python my_script.py
airlean analyze run.jsonl --report report.md
```

- **Custom kernels:** check `mx.fast.metal_kernel`, `torch.mps.compile_shader`, or standalone
  `.metal` files ([docs/custom-kernels.md](docs/custom-kernels.md)).
- **Python API & pytest:** use `airlean.check(fn, ...)`, `with airlean.capture():`, or
  `pytest --airlean` ([docs/api.md](docs/api.md)).
- **CI / GitHub Action:** [`qwopqwop200/airlean-action`](https://github.com/qwopqwop200/airlean-action) supports `check`, `kernel`, `pytest`, and
  `osv` modes ([docs/usage.md](docs/usage.md#github-action); free hosted macOS runners automatically
  degrade to `--no-gpu`, while full GPU replay runs locally on an Apple Silicon Mac).
- **Exit codes & output:** `0` no finding at the `--fail-on` tiers (check the coverage block), `1` finding, `2` usage error, `3` untrusted
  run, `4` tool/Lean error ([docs/usage.md#exit-codes](docs/usage.md#exit-codes)). Outputs go under `out/` in
  a checkout or `~/.cache/airlean` for wheel installs ([docs/usage.md](docs/usage.md#output-directory)); clean them with `airlean clean`.

<details>
<summary><strong>Reproducing a known MLX 0.32.4 bug (<code>ml-explore/mlx#4772</code>)</strong></summary>

With `mlx==0.32.4` installed, a one-line `layer_norm` call reproduces a thread-local `alloca`
out-of-bounds write that Metal's own shader validation cannot see:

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

<details>
<summary><strong>All CLI commands</strong> (run <code>airlean --help</code> or see <code>docs/usage.md</code>)</summary>

| Command | Purpose |
|---|---|
| `airlean check` | Record a program and run the full analysis pipeline in one step |
| `airlean record` / `analyze` (alias: `analyse`) | Record launches to `.jsonl` and analyse them separately or repeatedly |
| `airlean kernel` | Analyse a single kernel from a `.metal` file without a host program |
| `airlean prove` | Prove a kernel meets a specification for all inputs, or refute it ([docs/analyses.md#prove-mode](docs/analyses.md#prove-mode-airlean-prove)) |
| `airlean explain` | Step through a finding's witness thread instruction by instruction |
| `airlean nan-origin` | Pinpoint the first launch that produced a `NaN` or `Inf` |
| `airlean export` / `report-fp` | Package a single launch into a self-contained repro or redacted false-positive bundle |
| `airlean verify` | Re-check exported witness certificates in Lean 4 |
| `airlean report` | Convert findings into SARIF, JUnit XML, Markdown, HTML, GitHub annotations, or suppression TOML |
| `airlean diff` | Compare two saved findings JSON documents (added, resolved, tier/coverage deltas) |
| `airlean merge` / `stream` | Merge `--shard K/N` reports or incrementally analyse rotated recording segments |
| `airlean rec` | Inspect, validate, rotate, pack (with weight redaction), or unpack recordings |
| `airlean perf` | Report non-tiered performance facts (GPU timing, dead/no-op writes, SIMD access patterns, `perf diff`) |
| `airlean osv` | Export public known bugs in OSV 1.6.0 format or check installed library versions offline |
| `airlean diagnose` | Run non-tiered operational diagnostics (GPU timeouts, buffer growth, selection drift, utilization) |
| `airlean setup` / `doctor` / `demo` / `env` | Build the recorder / `airlean-bin` (`--lean`) / toolchain setup, check host/probes, run the guided demo, or print shell exports to record commands |
| `airlean selftest` | Run AIRLean's own known-bug and control cases on this machine |
| `airlean clean` / `completion` | List/remove artifacts under `out/` or emit bash/zsh/fish shell completions |

Source checkouts also expose `airlean dev` (`suite`, `regress`, `fuzz`, `repro`, `versions`, `facts`, `hunt`, `upstream-check`, `fuzzsan`, `fuzz-model`).

</details>

## Reading the results

| Tier | Meaning | Printed by default |
|---|---|---|
| `CONFIRMED` | Observed on the real GPU (shader-validation error, nondeterministic output, or reference mismatch) | Yes |
| `DEFINITE` | Lean AIR evaluator shows a concrete faulty execution on real inputs with no guessed values on the path; or a Lean-checked rule-based finding (static lint, launch-limit, symbolic, or inter-dispatch/API rule) | Yes |
| `SUSPECT` | Depends on guessed data, or matches a pattern that may be harmless (e.g. writing the same value twice) | Only with `--all` |

Only a Lean 4 checker can promote a finding to `CONFIRMED` or `DEFINITE`
([docs/findings.md](docs/findings.md)).

## Overhead

Median wall-clock time (including interpreter startup) across 3 runs on an Apple M4 Pro (14 CPU
cores, 48 GB, macOS 27.2 (26B123)), warm caches, idle machine, using three representative workloads from
[scripts/ledger.py](scripts/ledger.py). These are representative local `airlean check --keep` timings
on `Apple M4 Pro / macOS 27.2 (26B123)` rather than committed CI/ledger artifacts; the last column is
the kept recording size (`--keep`).

| Workload | Dispatches | Plain run | `airlean record` | `airlean check` | Recording on disk |
|---|---:|---:|---:|---:|---:|
| MLX 0.32.5: tiny Llama-style model, 4-bit weights, 8 tokens | 495 | 0.26 s | 0.60 s | 24 s | 13 MB |
| PyTorch 2.15.0 MPS: small CNN, batch of 4 | 23 | 0.78 s | 1.6 s | 6.1 s | 136 MB |
| llama.cpp b13115 `llama-completion`: stories15M q4_0, 4 tokens | 438 (12 snapshotted)\* | 3.9 s | 6.0 s | 174 s\* | 1.3 GB |

\* The llama.cpp run hit the default 1 GiB snapshot payload budget (`AIRLEAN_RECORD_MAX_BYTES`) early,
so 426 of 438 total recorded dispatches were analysed without buffer snapshots (`tests/golden/ledger.json`
reports the same `438` dispatches grouped into `190` deduplicated launches, and the `1.3 GB` on-disk
footprint includes recording metadata and AIR libraries beyond the `1 GiB` snapshot payload budget);
raise `AIRLEAN_RECORD_MAX_BYTES` for full snapshots on larger models.

## Stability & limitations

**1.x stability (from `1.0.0`):** Once `1.0.0` is tagged and released, CLI commands and flags, exit
codes (`0`–`4`), `findings-v1` and frozen `docs/schema/*-v1.json` outputs (other JSON outputs such
as `perf`, `prove --json`, and `--witness` are provisional in `1.0`), recording format `2.x`
readability, the Python API, the `pytest --airlean*` plugin options, and the public `mtlrec_*` C
exports stay backward-compatible across `1.x` ([docs/compat.md](docs/compat.md#stability)).
Verdicts themselves are not frozen (bug fixes and false-positive demotions ship in patch releases),
and the 15 `--preview` checkers stay capped at `SUSPECT` (or at their prior tier for promotion-only rules like `neighbour-fill`) by default until graduated in a `1.x`
minor release.

- **Hardware-validated profiles:** hardware-measured rules and bit-exact GPU agreement are
  unlocked per build by declarative profiles in `airlean/hw/profiles/*.json` (currently **Apple M4
  Pro / macOS 27.2 (26B123)**; see [docs/compat.md](docs/compat.md)). On other Apple Silicon chips
  (M1–M3, M5) or macOS builds, `hwGate` caps findings resting on unverified measured rules at
  `SUSPECT` while specification-only rules stay `DEFINITE`/`CONFIRMED`. To expand the tested matrix,
  submit a full or partial profile with `scripts/hw_profile.py --write` or run
  `airlean selftest --share` and open a hardware validation report.
- **Recorded executions only:** findings apply to the shapes and launch configs that actually ran
  (the differential fuzzer explores unseen shapes).
- **Apple system kernels, Metal 4 tensors & textures:** MPS/MPSGraph kernels get GPU replay only
  and stay `SUSPECT` (`--live-validation` and `--apple-air` expand coverage); Metal 4 tensors have
  preview models; buffer-backed 2D textures replay with exact inputs while standalone textures
  (`1D`/`2D`/`3D`/`Cube`/`Array`/`Depth`) replay zero-initialized as inexact inputs. Unsupported
  launches are always counted in coverage.
- **PyTorch `TorchDispatchMode`:** enabled during recording for tensor extents and Python call
  sites; a few composite ops behave differently under it (`--no-torch-mode` disables it;
  [docs/usage.md](docs/usage.md#airlean-record--airlean-analyze)).
- **Numerical accuracy:** non-UB accuracy bugs are handled by the fuzzer against float64 error
  bounds, which loosen on larger float16/bfloat16 inputs
  ([docs/findings.md](docs/findings.md#tolerances-of-the-numeric-oracles)).
- **Driver compiler (AIR → GPU ISA):** a 4-launch budgeted differential sample runs by default
  (`--no-diffexec` disables it; `--diffexec` expands it up to 50 launches).

## Related work

AIRLean was inspired by [TensorLean](https://github.com/TensorLean/TensorLean) and sits alongside
both Lean-based GPU verifiers (targeting NVIDIA PTX) and Metal/OpenCL/CUDA sanitizers:

| Project | Approach | Difference from AIRLean |
|---|---|---|
| [TensorLean](https://github.com/TensorLean/TensorLean) ([arXiv 2612.05654](https://arxiv.org/abs/2612.05654)) | PTX semantics in Lean + SMT; proves kernels race-free, terminating, and correct against a spec | Static and spec-driven, NVIDIA; AIRLean needs no spec and checks recorded launches |
| [lean_kernel_verify](https://github.com/facebookresearch/lean_kernel_verify) | Translates PTX to a small IR; Lean decides verdicts on concrete inputs from case files | Closest design; NVIDIA Triton/CuTe, hand-written case files, no GPU replay |
| [tx-verify](https://github.com/mlc-ai/tx-verify) | Lean model of PTX with per-kernel assumptions | Static, NVIDIA |
| [fencepost](https://github.com/jacksonking109/fencepost) | Injected Metal library checking races between encoders on untracked resources | Metal, but inter-encoder ordering only; does not inspect kernel internals |
| [Oclgrind](https://github.com/jrprice/Oclgrind), [GPUVerify](https://github.com/mc-imperial/gpuverify), [Faial](https://gitlab.com/umb-svl/faial), compute-sanitizer | Interpreters, static verifiers, and sanitizers for OpenCL/CUDA | Other platforms; no Lean verdicts |

AIRLean combines compiled AIR evaluation, real GPU replay, and Lean-checked verdicts for
unmodified Apple Metal programs, covering memory safety, races, inter-dispatch hazards, NaN
origins, precision, and integer overflow.

## Documentation

Full index in [docs/README.md](docs/README.md). Key pages:

| Page | Covers |
|---|---|
| [docs/usage.md](docs/usage.md) & [docs/custom-kernels.md](docs/custom-kernels.md) | Full CLI options, CI, `out/`, troubleshooting, and custom Metal kernels |
| [docs/findings.md](docs/findings.md) & [docs/usage.md#exit-codes](docs/usage.md#exit-codes) | Finding tiers, false-positive rules, and exit-status contracts |
| [docs/api.md](docs/api.md) & [docs/analyses.md#prove-mode](docs/analyses.md#prove-mode-airlean-prove) | Python API, `pytest --airlean`, and specification proofs (`airlean prove`) |
| [docs/architecture.md](docs/architecture.md) & [docs/lean.md](docs/lean.md) | Pipeline architecture, trust base, and Lean 4 proofs |
| [docs/benchmark.md](docs/benchmark.md) | Benchmarks, validation, reproduction levels, and library kernel coverage |
| [docs/compat.md](docs/compat.md) | Tested hardware/OS/library matrix and stability rules |
| [BUGS.md](BUGS.md), [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases) | 49-bug ledger and release/verdict history (no releases published yet) |

## Contributing & license

Contributions, bug reports, and false-positive reports are welcome — see
[CONTRIBUTING.md](.github/CONTRIBUTING.md) (include `airlean --version` in bug reports). For security
issues or unreported upstream library bugs, follow [SECURITY.md](.github/SECURITY.md).

Licensed under Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). The initial design borrowed
ideas from TensorLean; no TensorLean code is included. Apple, Metal, and macOS are trademarks of
Apple Inc.; PyTorch is a trademark of The Linux Foundation; Lean is a trademark of Lean FRO, LLC.
This project is not affiliated with or endorsed by Apple Inc., the MLX project, the PyTorch
Foundation, or Lean FRO.
