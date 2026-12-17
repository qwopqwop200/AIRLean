# Roadmap

## What AIRLean does today

AIRLean records the Metal compute launches of an unchanged program (MLX, PyTorch MPS,
llama.cpp/ggml, ExecuTorch, OpenMM, tinygrad, candle, CubeCL, MNN, or any other Metal user) and
checks them with GPU shader-validation replay, a Lean 4 evaluator of the compiled AIR, static
32-bit overflow and symbolic analyses, and a differential fuzzer against float64 references. Every
CONFIRMED and DEFINITE verdict is decided by one of 12 Lean 4 executables built from proofs with
zero `sorry` and only standard axioms, sealed via `AIRLEAN_SEAL_LOG`, and verifiable via
`airlean verify`. Anything no Lean checker confirms stays SUSPECT, and unanalysed launches are
counted explicitly in coverage. [README.md](README.md) shows how to run it,
[docs/lean.md](docs/lean.md) what is proved, and [BUGS.md](BUGS.md) what it has found.

The items below are planned, not promised. The rule that decides their order is the tool's one
promise: no change may make a false CONFIRMED or DEFINITE finding, or a false clean run.

## Road to 1.0

Criteria before tagging 1.0.0:

1. PyPI wheels are the documented install path, and `doctor`, `demo` and `selftest` pass from an
   installed wheel.
2. The Python API is out of provisional status after two minor releases with no breaking changes.
3. At least two verified builds are in `doctor.TESTED` (across GPU families / macOS majors, or
   self-verified per-fact probes on other chips) with a documented support window.
4. No open `false-positive` issues, and a published false-positive rate per 1,000 analysed launches.
5. A release gate runs preflight, the full GPU gate and the ledger on real hardware before tagging.
6. The GPU gate runs automatically on a self-hosted runner rather than manual launchd jobs.
7. A tagged `@v1` GitHub Action with a documented baseline workflow.
8. Every public bug in `BUGS.md` is reported upstream and `scripts/prepublish_audit.py` reports
   zero lead rows.
9. A second maintainer or documented bus-factor plan and security response expectations.
10. Metal 4 tensor-op checkers are either graduated from preview or explicitly excluded from 1.0
    guarantees.
11. Published benchmark numbers are reproducible from a commit in the public repository.

## Proofs and the trust base

The theorems are about the Lean model; [docs/lean.md](docs/lean.md), section "Not done", lists
what is tested but not proved. Planned:

- **Remaining monitor and finder proofs.** Extend `Sem/ShadowSound.lean`, `Sem/MemShadowSound.lean`,
  `Sem/FinderSound.lean`, and `Sem/FinderSoundSh.lean` to cover executable root/may-write tables,
  calls and frames, `MemSh` overlay and parallel-TG access-set log modes, `fnext`, `RaceDet`,
  `Tensor` parametricity, and end-to-end `mstep` induction.
- **Evaluator-as-model beyond one function.** Extend `Sem/EvalModel.lean` from single-function
  private-memory simulation to calls, allocas, and shared memory.
- **Promote Stage 8 checkers to proved DEFINITE + `airlean-check` replay.** Prove and replay
  `simdgroup_barrier` divergence (`simdBarCheckOne`), intra-threadgroup texture races
  (`Texture.TF.race`), `PackedFloat` RTZ/saturation/MX-plane theorems, misaligned atomics/allocas
  in `Replay.lean`, and `Rec/DeciderCert.lean` / `Rec/Cert.lean` soundness.
- **Stage C and prove-mode links.** Prove the translation of `int-overflow` claims with unknown
  values in private memory or vectors, and connect the Lean scheduler to `Atomics.lean`,
  `SimdPhases.lean`, and `Grid.lean`.
- **Fuzz error bounds.** Prove remaining numerically-checked bounds (`addmm` epilogue, masked and
  quantized products, per-element ulp models, attention, and RoPE).
- **Retire `tests/sem_ref`** once `leandiff` and standalone Lean semantics tests replace its
  remaining differential-oracle role.

## Evaluator 100% coverage & fewer SUSPECT verdicts

- **100% static MLX and llama.cpp coverage.** Model `air.load.system_coherent.*` /
  `air.store.system_coherent.*` (MSL 3.2 `coherent(device)`, unblocking the final 3 MLX kernels)
  and non-cooperative `dv`/`tg` `matmul2d::run` plus remaining Metal 4.1 tensor ops
  (`get_stride`/`is_null`/scaled `v2`, unblocking the final 12 llama.cpp kernels).
- **Remaining evaluator gaps.** Fix `simdgroup_matrix` private-memory/transposed-origin/`.apx`
  blind spots; remove unnecessary `.apx` taint on `air.frexp` and support vector/shared-pointer
  `frexp`/`sincos`; add missing LLVM float/vector-reduction intrinsics (`llvm.minimum`/`maximum`,
  `llvm.vector.reduce.*`, `nearbyint`/`roundeven`/`powi`); expand 64-bit/float/ordered atomics;
  enforce read-only `constant` (`addrspace(2)`) writes and generic `addrspacecast`; extend texture
  modelling (atomics, `get_num_samples`, `sample_compare`, nonzero offsets, sample races); add
  `i128`, `<N x i1>` bitcast/memory encoding, and aggregate `freeze`.
- **Pipeline, caching, and Stage C / `prove` / overflow.** Improve cross-run `cache.py` hit rates
  with dylib invalidation and linked/chained caching; preserve Stage A reconstructed inputs for
  `data_dep` splits; activate `tg_extra_time` adaptive sampling and 2D/3D/penultimate TG sampling;
  pass linked AIR to Stage C, overflow, and NaN stages; strengthen Stage C, `prove`, and
  `overflowcheck` loop/symbolic/interprocedural coverage.

## Recording, hardware probes, and Metal 4 hazards

- **M4 Pro hardware probes.** Measure Metal 4 queue/encoder ordering overlaps to lift the Metal 4
  `dispatch-race` SUSPECT cap; run cross-chip / OS-update probe drift checks against
  `research/results.json`.
- **Metal 4 barriers and resource aliasing.** Model stage-exact, intra-encoder position-exact, and
  visibility-aware Metal 4 barriers/fences in `CmdOrder`; detect cross-object `MTLHeap` /
  `makeAliasable`, buffer-backed texture vs raw buffer, indirect-args/ICB-range, and
  `MTLBarrierScopeTextures` hazards in `HazardRules.lean`.
- **Recorder completeness and Guard Mode.** Implement opt-in `MTLREC_GUARD=1` (`mprotect`/signal
  host-access tracking) for live host-GPU races, Metal 4 `EventSync` and `q_signal` API rules,
  off-thread writing, and buffer-backed/non-2D texture and private-buffer snapshot improvements.
- **Stage A/D coverage.** Unblock texture-bound launches and indirect dispatches via Stage A
  chaining; extend `_bind_textures` to Stage 8 texture kinds/formats; use `MTLREC_AFTER` snapshots
  as a Stage D oracle.

## Fuzzer, precision, CLI UX, and targets

- **Fuzzer and diagnostics.** Coverage-guided kernel/FC harvesting, broader view/rank/dtype/graph
  and ggml/quantized fuzzing, automatic recording replay of nondeterministic SUSPECT fuzz cases,
  cross-library precision-loss triage, and sharper `nan-origin` / `explain --patch` UX.
- **CLI, reporting, and integrations.** Monorepo `.airlean.toml` discovery with `--config` /
  `--no-config`, shell completions (`airlean completion`), structured `pytest_plugin.py` exports
  (`--airlean-sarif`/`--airlean-json`/`--airlean-html`), expanded `action.yml` gates, and
  `airlean.bench` / `airlean hunt` expansion to `tinygrad`, `llama.cpp`, and MLX git-commit bisect.
- **New free Apple Silicon targets.** Native drivers for WebGPU (`wgpu`/Naga and Dawn/Tint),
  `mlx-swift`, Slang (`slangc -target metal`), MoltenVK / SPIRV-Cross compute, and small
  open-weight `mlx-vlm` / `mlx-audio` workloads.

## Not planned

Out of scope for now (would require strong new evidence to revisit):

- **Semantics**: translation validation of Apple's back end, a reverse-engineered GPU ISA,
  formal verification of the Python code, and mutation testing of AIRLean's Python.
- **Graphics & private Apple intrinsics**: render, vertex, fragment, mesh and tile shaders
  (including `discard`), and Apple-private GPU intrinsics.
- **Apple internals**: value bugs inside MPS kernels, MPS function constants, Espresso, MPSImage,
  ray tracing, Core Image, and the ANE. MPS launches are replayed on the GPU and capped at SUSPECT.
- **GPU-encoded indirect commands**: `MTLIndirectComputeCommand` exposes setters only, so
  commands encoded on the GPU cannot be read back; they remain reported as "cannot check".
- **Targets & environments**: jax-metal, Taichi, ONNX Runtime (non-WebGPU), and Chrome WebGPU; GPU
  families other than Apple silicon; older macOS releases; iOS Simulator, Mac Catalyst and Rosetta
  processes.
- **Caching**: data-independent result caching (skipping re-evaluation across different buffer
  contents risks false cleans).
- **Noisy detection**: using an LLM as an oracle or judge, invalid-argument crash fuzzing,
  evolutionary launch-configuration mutation, all-sizes race-freedom proofs, ported CUDA race
  detectors, redundant-barrier or FP-exception reports, and fast-math poison as findings.
- **Performance verdicts**: bank conflicts, occupancy, and a performance tier in the exit code.
  Performance diagnostics stay separate from correctness findings.
- **Packaging and infrastructure**: Homebrew, conda-forge, Docker, an LSP or editor extension,
  a standalone docs site, GPU jobs on hosted CI, and automated upstream issue filing.
- **Security extras**: sandboxing the recorded program or VM replay of untrusted recordings.
- **Formats**: a new binary container, writing legacy recording formats, or upgrading recordings
  in place.
