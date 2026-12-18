# Kernel coverage

Which of the compute kernels that MLX, PyTorch (MPS) and llama.cpp (ggml-metal) ship has AIRLean
ever run, analysed or value-checked? `python -m airlean.coverage` (`airlean/coverage.py`) measures
it from the files under `out/`.

This page tracks library-kernel coverage across recorded workloads. It is not a claim about any one
analysis: what one run covered is the coverage block that run prints
([usage.md](usage.md#coverage-block)), and those counts are decided in Lean from the run's own facts
([lean.md](lean.md#coverage-claims-coverageruleslean-coverageproofslean-coveragechecklean)).

## Three measures, kept apart

| Measure | A kernel counts when | Measured per kernel |
|---|---|---|
| **recorded** | a JSONL file under `out/` names it: a recording, or the result file of an analysis of one | yes |
| **analysed** | stage A replayed or stage B ran at least one of its launches | no; an upper bound is the recorded kernels minus those only the recorded fuzz-catalog pass reached (that pass keeps no buffer snapshots, so its launches are never analysed) |
| **value-checked** | an oracle compared its output with a reference (the fuzzer, stage D, the ggml audit) | no; plain fuzzer runs are not recorded |

A recorded kernel is not necessarily analysed, and an analysed one is not value-checked: the
sanitizer stages look for undefined behaviour, not wrong values.

## Headline

The figures below are counts of one committed file,
[coverage-exercised.txt.gz](coverage-exercised.txt.gz): the kernel names of each library that
the recordings and results under a local `out/` directory named when the file was made (its header
gives the date of the scan; most of those recordings are deleted, the name file is what remains). `gzip -dc` prints it: a
header with the counts, then one line per kernel (library, name, and `catalog-only` when only the
fuzz-catalog pass reached it). `tests/test_coverage.py` checks that the table matches the file.

| Library (version of the universe) | Shipped kernels | Recorded | At most analysed | Value-checked |
|---|---|---|---|---|
| MLX 0.32.5 | 19,723; JIT slots 1,142 | 2,293 (11.6%); JIT slots 182 of 1,142 | 1,828 | not measured |
| PyTorch 2.15.0 MPS | 19,455 | 2,435 (12.5%) | 1,548 | not measured |
| llama.cpp b13115 | 1,504 | 240 (16.0%) | 240 | not measured |

About one kernel in eight has been recorded in that snapshot. The numbers describe a historical
scan from one machine, not a limit of AIRLean; running the scanner against your own `out/`
directory measures your local coverage.

## How it is measured

- **Universe** (every kernel a library ships):
  - MLX: the function table of `mlx.metallib`, plus the kernels MLX compiles at run time
    (`indexing.cpp`, `slicing.cpp`, `hadamard.cpp`: gather, gather_front, gather_axis, scatter,
    scatter_axis, masked_assign, compute_dynamic_offset, hadamard). Their names carry unbounded
    template parameters, so they are counted as *JIT slots*: family x dtype signature (x reduce op
    for scatter), an upper bound since the API does not accept every combination. `mx.compile`
    fused kernels and `mx.fast.metal_kernel` kernels are made per program and have no universe.
  - PyTorch: the metallib embedded in `libtorch_cpu.dylib` (two are embedded, one per OS
    generation; the union is counted).
  - ggml: every `[[host_name("...")]]` instantiation and every non-template `kernel void` in
    `ggml/src/ggml-metal/kernels/*.metal` of the llama.cpp checkout (ggml compiles its embedded
    source at run time).
- **Recorded**: every `"kernel"` field of every JSONL file under `out/` (skipping `out/venvs`,
  `out/cache`, and `out/air`, as well as `.meta.jsonl`, `.after.jsonl`, and `.gpu.jsonl` side
  files). Files are streamed in chunks; the per-file result is cached by size and mtime in
  `out/cache/coverage/scan.json`, so a repeated run is fast.
- **Fuzz-catalog pass**: plain fuzzer runs are not recorded, so `--record-fuzz-catalog` adds one
  recorded pass over the whole fuzz catalog (10 generated cases per op, no value checks, no buffer
  snapshots).
- **Names to families**: `parse_kernel()` splits an instantiation name into family, dtypes and
  variant (`steel_gemm_fused_nn_float32_float32_bm64_bn64_bk16_wm2_wn2` -> `steel_gemm_fused_nn`,
  float32, `bm64_...`). Names are matched exactly, so a kernel recorded with an older library
  version counts only when its name did not change.
- **API column**: which Python API reaches a family, from the kernel-name construction in MLX's
  and PyTorch's sources (best effort). The "fuzz catalog ops" column is a name match against
  `airlean/fuzz` op names, a hint and not proof of reachability.

Run it (MLX and PyTorch default to the venvs under `out/venvs/`, while ggml defaults to
`out/build/llama.cpp-b13115/...`; `--mlx-metallib`, `--torch-dylib` and `--ggml-src` point
elsewhere):

```bash
python -m airlean.coverage --md out/results/coverage.md --json out/results/coverage.json \
    --record-fuzz-catalog mlx=out/venvs/mlx0325/bin/python \
    --record-fuzz-catalog torch=out/venvs/torch215/bin/python
```

The Markdown output has per-library and per-dtype tables, the families with most never-exercised
kernels, the families never exercised at all, and the recorded kernels outside the universes
(Inductor and `mx.compile` kernels, other library versions, Apple MPS kernels). `--json` lists,
per family, every never-exercised instantiation name. `--md FILE` replaces the block between the
`BEGIN GENERATED` and `END GENERATED` markers of FILE; a FILE without the markers is overwritten
with a `# Kernel coverage` heading and the generated block alone, so point it at a file under
`out/` (this page has no markers).

## Where the holes are

From the generated tables of the same scan (rerun the command above for the figures):

- **Dtype corners.** Ops are instantiated for 10-15 dtypes and several layout variants
  (`dense`, `strided`, `scalar`, `broadcast`, `cast`, `g1`..`gn4large`), and the fuzzer's default
  dtypes and layouts reach few of them. PyTorch's unsigned, float8, complex and bool kernels and
  MLX's bool and narrow integer kernels are the least covered.
- **Whole families never run.** Among them: MLX's 64-bit-index (`*_large`) reductions and some
  quantized matmul kernels (`affine_gather_qmm_*`, `affine_qvm_splitk`); PyTorch `conv3d_mpp`,
  special polynomials, the fused optimizers, `index_copy`/`index_fill`/`index_reduce`; ggml's
  flash-attention vector kernels and Metal 4 tensor-API kernels.
- **Not reachable here:** MLX NAX kernels (need an M5 GPU), MLX `complex32_t` FFT kernels
  (float16 input is promoted to complex64 first), MLX `rbits` (every public random API makes the
  key contiguous and runs `rbitsc`), MLX `fence_*` and `input_coherent` (internal
  synchronisation). ggml's tensor-API kernels run only where ggml enables the tensor API (M5 and
  later by default; `GGML_METAL_TENSOR_ENABLE=1` forces it).

Fuzz families written to close these holes are spread across the fuzzer op modules:
`airlean/fuzz/ops_cov_torch.py` (`grad_act2`, `grad_misc`, `unpool`, `sort`, `cmp` including
`gcd`/`lcm`/`cat`, and `ternary` `addcmul`/`addcdiv`), `airlean/fuzz/ops_cov_mlx.py` (`cmp`,
`select`/`where`, `index_dt` scatter/scatter_axis corners, and `gated_delta`), plus
`ops_torch_grad.py` (`grad_layer_norm`, `grad_interpolate`), `fused_optim.py` (`fused_optim`),
`random_ops.py` (exact-invariant `random_ops`), `ops_torch_big.py` (unsigned dtypes),
`ops_mlx_extra.py` (`fp_quantized_matmul`, `fp_gather_qmm`), and `ops_mlx_extra2.py`
(`sdpa_vjp`, `sdpa_ext`). Remaining holes with
partial or no fuzz family yet (missing instantiations, dtype corners, sizes past 2^31 elements,
non-contiguous layouts):

1. Sizes past 2^31 elements on the remaining `*_large` kernels (`airlean/fuzz/large.py`).
2. Additional attention variants (`steel_attention_split`/`dsplit`, `sdpa_split_reduce`,
   PyTorch `prefill_attention` and `sdpa_vector_2pass` across remaining head dims and masks).
3. ggml flash-attention vector kernels and tensor-API kernels (`GGML_METAL_TENSOR_ENABLE=1`).
4. PyTorch `F.conv3d` (`conv3d_mpp`) and statistical distribution checks on random generators
   beyond exact invariants.

## Model-level targets

Small models run end to end under `airlean check`. `airlean/targets/models.py` defines them and

```bash
python scripts/model_targets.py [NAME ...] [--workers N] [--sem-time-limit S] \
    [--models DIR] [--sweep N] [--sweep-seed SEED] [--sweep-only]
```

runs them, one `check` per target, and prints one row per target: launches recorded, the share
analysed, the share analysed on exact inputs (check's N of M), launches identical to an analysed
one, and the CONFIRMED/DEFINITE findings. Each target is a control: such a finding fails the run
unless the target lists it in `Target.known` as an adjudicated bug. Weights are random (seed 0)
except the two ggml-org GGUF files and whisper.cpp's `ggml-tiny.en`; the Mamba, Mamba2 and RWKV7
GGUF files are made by llama.cpp's own converter from random checkpoints. Model files go to a
temporary folder (`--models DIR` keeps them).

| Target | What it reaches |
|---|---|
| gguf_moe_q8_0 | ggml-org stories15M_MOE, q8_0: `mul_mat_id` |
| gguf_lfm2_q4_k | ggml-org LFM2-test-ci-80M, q4_K_M: short convolution (`ssm_conv`) and attention |
| gguf_mamba | Mamba, f16: `ssm_conv`, `ssm_scan` |
| gguf_mamba2 | Mamba2, f16: `ssm_scan` with groups |
| gguf_rwkv7 | RWKV7, f16: `rwkv_wkv7` |
| whisper_tiny_en_fa | whisper.cpp ggml-tiny.en, flash attention |
| whisper_tiny_en_nofa | the same with soft_max attention |
| mlx_lm_dense_q4 | mlx-lm Llama, 4-bit: `affine_qmm_t`, `affine_qmv`, `sdpa_vector_2pass` |
| mlx_lm_dense_fp16 | mlx-lm Llama, float16: half-precision dense matmul, norms and attention |
| mlx_lm_dense_bf16 | mlx-lm Llama, bfloat16: bfloat16 dense matmul, norms and attention |
| mlx_lm_moe_q4 | mlx-lm Mixtral, 4-bit: `affine_gather_qmm_rhs`, `affine_gather_qmv` |
| mlx_vlm_vit_fp16 | mlx-vlm vision transformer, float16: patch conv, ViT attention and norms |
| mlx_vlm_vit_bf16 | mlx-vlm vision transformer, bfloat16: patch conv, ViT attention and norms |
| mlx_audio_kokoro_fp16 | mlx-audio Kokoro-style speech blocks, float16 |
| mlx_audio_mel_bf16 | mlx-audio mel-spectrogram / audio frontend, bfloat16 |
| hf_llama_train | transformers Llama, float32: forward, backward, fused AdamW |
| hf_llama_train_fp16 | transformers Llama, float16: forward, backward, fused AdamW |
| hf_llama_train_bf16 | transformers Llama, bfloat16: forward, backward, fused AdamW |
| hf_mixtral_train | transformers Mixtral, bfloat16: forward, backward, fused AdamW |

The share analysed on exact inputs is low for decoding models: decoding repeats launch
signatures, and `check` snapshots each signature at most twice (`MTLREC_DEDUPE_N`). The PyTorch
targets' unanalysed launches are Apple MPS code (stage B skips it unless `--apple-air`) and
launches with tensor operations. The `*_fp16` and `*_bf16` targets cover the half-precision
instantiations directly.

`airlean.targets.sdcpp` reuses the ggml Metal target for `stable-diffusion.cpp` diffusion
kernels (`conv2d`/`im2col`, `GROUP_NORM`, `UPSCALE`/`PAD`, attention/activations), either via
ggml's `test-backend-ops` (`SD_OPS_RUNS`) or a `sd-cli` binary with a small random-weight
checkpoint. `airlean.targets.executorch` records and analyses ExecuTorch's Metal test suite
(`tests/run_metal_test.sh` / `backends/apple/metal/tests/run_metal_test.sh`), reusing the
Inductor runtime-kernel uniquification and pipeline utilities. `airlean.targets.candle`
discovers and records Rust `candle` Metal test binaries (and `airlean.fuzz.candle_backend`
provides the fuzzer adapter). `airlean.targets.ollama_mlx` records and analyses Ollama's
`mlxrunner` binary (or `go test -c` test binary) with stage B focused on its custom Metal
kernels. `airlean.targets.openmm` is the first non-ML target, recording OpenMM Metal
(`openmm-metal`) Python MD workloads and `TestMetal*` C++ binaries (atomics and pairwise
force reductions). `airlean.targets.cubecl` records Rust CubeCL/Burn Metal test binaries,
`airlean.targets.mnn` records Alibaba MNN Metal (`-DMNN_METAL=ON`) test and benchmark binaries,
`airlean.targets.core_ai` records Core AI / custom Metal kernel harnesses while isolating Apple
framework dispatches, and
`airlean.targets.{webgpu,mlx_swift,slang,moltenvk,mlx_multimodal}` cover WebGPU (`wgpu`/Dawn),
`mlx-swift`, Slang, MoltenVK / SPIRV-Cross compute, and `mlx-vlm`/`mlx-audio` workloads.

Not covered by a target: Core ML (Core ML's GPU path is MPSGraph and Apple kernels, whose
findings stay SUSPECT).

## Stage B support (`--support`)

`python -m airlean.coverage --support PATH...` reads every kernel of a `.ll` file or directory, a
`.metallib` or a recording (`.jsonl`) and lists the constructs the Lean finder (stage B) stops at
(`lake exe coveragecheck`, `lean/AIRLean/Coverage/Support.lean`):

- a kernel argument it cannot bind;
- an instruction it compiles to a stop;
- a call of a function it does not model: collectives, tensor operations and texture calls by the
  finder's own rules, any other call by asking the finder's operations for it.

A launch of such a kernel runs until it reaches the construct and then counts as "unsupported
construct". The list is an upper bound per kernel (the construct may sit on a path a launch never
takes), and it does not see stops that depend on values (an operand outside a modelled case, a
launch's limits). `--json FILE` keeps the per-kernel lists; for recordings the table also counts
launches.

### Committed support ledger

The figures below come from [stageb-support.json](stageb-support.json) (commit `6900fa6d`,
Metal toolchain `32023.922`); `tests/test_coverage.py` checks that the tables match the file.

| Library | Shipped kernels | Statically blocked | Supported share | Blocking constructs |
|---|---:|---:|---:|---|
| MLX 0.32.5 | 19,723 | 0 | 100.00% | — |
| PyTorch 2.15.0 MPS | 19,455 | 0 | 100.00% | — |
| llama.cpp b13115 | 1,643 | 0 | 100.00% | — |

(The Headline table above counts 1,504 ggml kernels parsed from 41 `.metal` source files by
`coverage.ggml_kernels`; `stageb-support.json` counts 1,643 compiled AIR kernels across 39
compiled ggml shader files.)

Runtime value-dependent stop histogram from a dedicated run of the four ledger workloads
(`scripts/ledger.py`, `fixed_sampling`; launch counts differ slightly from the separate committed
`tests/golden/ledger.json` snapshot) plus `torch_conv_mpp`:

| Workload | Library | Launches | Analysed | Apple code skipped | Value-dependent stops |
|---|---|---:|---:|---:|---|
| `mlx_tiny_lm_q4` | mlx 0.32.5 | 280 | 280 | 0 | 0 |
| `torch_tiny_lm_f16` | torch 2.15.0 | 163 | 75 | 88 | 0 |
| `torch_cnn` | torch 2.15.0 | 19 | 8 | 11 | 0 |
| `torch_conv_mpp` | torch 2.15.0 | 6 | 6 | 0 | 0 |
| `llama_s15m_q4_0` | llama.cpp/ggml b13115 | 215 | 215 | 0 | 0 |
