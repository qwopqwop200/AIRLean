# Roadmap

## What AIRLean 1.0 does today

AIRLean records the Metal compute launches of an unchanged program (MLX, PyTorch MPS,
llama.cpp/ggml, ExecuTorch, OpenMM, tinygrad, candle, CubeCL, MNN, WebGPU/wgpu/Dawn, mlx-swift,
Slang, MoltenVK, or any other Metal user) and checks them with GPU shader-validation replay, a
Lean 4 evaluator of the compiled AIR (0 statically blocked kernels across MLX, PyTorch MPS, and
llama.cpp), Metal 4 ordering/barrier/aliasing/guard-mode hazard checks, static 32-bit overflow and
symbolic analyses, and a differential fuzzer against float64 references. Every CONFIRMED and
DEFINITE verdict is decided by one of 12 Lean 4 executables built from proofs with zero `sorry`
and only standard axioms, sealed via `AIRLEAN_SEAL_LOG`, and verifiable via `airlean verify`.
Anything no Lean checker confirms stays SUSPECT, and unanalysed launches are counted explicitly in
coverage. [README.md](README.md) shows how to run it, [docs/lean.md](docs/lean.md) what is proved,
and [BUGS.md](BUGS.md) what it has found.

The items below are planned for post-1.0 (`1.x`), not promised. The rule that decides their order
is the tool's one promise: no change may make a false CONFIRMED or DEFINITE finding, or a false
clean run.

## Post-1.0 (`1.x`) priorities

### Preview checker graduation

15 checkers remain gated behind `--preview` in `1.0.0` (including Metal 4 `tensor-op`,
`hazard-sem`, `dispatch-race-war-waw`, `host-race`, `hazard-unwritten`, `oob-annotated`,
`api-lifetime`/`api-concurrent`/`api-validation`, `non-resident`, `infinite-loop`, `precision`,
`linked-pipeline`, `neighbour-fill`, and `live-validation`; see
[docs/findings.md](docs/findings.md#preview-gate-findingsgate_preview)). Each is scheduled for
graduation review in `1.1.0` once it completes a release cycle with zero false positives on
controls and library test suites under `--preview`.

### Proofs and the trust base

The theorems are about the Lean model; [docs/lean.md](docs/lean.md), section "Not done", lists
what is tested but not proved. Planned:

- **End-to-end monitor and finder induction.** Extend `Sem/ShadowSound.lean`,
  `Sem/MemShadowSound.lean`, `Sem/FinderSound.lean`, and `Sem/FinderSoundSh.lean` to full `mstep`
  induction across calls, frames, `MemSh` overlay mode, root/may-write tables, parallel-TG
  access-set logs, and `RaceDet`.
- **Evaluator-as-model beyond one function.** Extend `Sem/EvalModel.lean` from single-function
  private-memory simulation to calls, allocas, and shared memory.
- **Stage C, `prove`, and fuzz bounds.** Prove remaining numerically-checked fuzz bounds
  (attention, RoPE, `addmm`/masked/quantized underflow terms, Winograd tile term) and connect the
  Lean scheduler to `Atomics.lean`, `SimdPhases.lean`, and `Grid.lean`.
- **AIR parser and recording reader verification.** Formulate and prove parser/reader soundness
  invariants for `lean/AIRLean/IR/Kernel.lean` and `lean/AIRLean/Rec/` (currently tested via
  differential fixtures rather than proved, forming one of the largest unverified surfaces in the
  Lean codebase).
- **Retire `tests/sem_ref`** once `leandiff` and standalone Lean semantics tests replace its
  remaining differential-oracle role.

### Hardware compatibility, telemetry-free metrics, and upstream coverage

- **Multi-chip `doctor.TESTED` expansion & onboarding template.** Validate MEASURED hardware rules
  and bit-exact evaluator agreement on additional Apple Silicon generations (M1–M3, M5/Apple10) and
  future macOS major releases, adding a structured hardware-report issue template and documented
  procedure for promoting community `airlean selftest --share` reports into `doctor.TESTED`.
- **Lean-blocked false-positive accounting.** Surface concrete counts of candidate findings
  demoted or refuted by Lean deciders (`verdictcheck`, `airlean-check`, `monitorcheck`, `fuzzcheck`)
  in benchmark reports to make the trust base's practical impact observable.
- **Continuous upstream bug hunting.** Keep expanding kernel/dtype/model coverage across MLX,
  PyTorch MPS, llama.cpp, WebGPU, and custom Metal ecosystems while maintaining a zero
  false-positive rate.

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
  a standalone docs site, GPU jobs on hosted or self-hosted CI, dedicated/always-on test servers,
  and automated upstream issue filing.
- **Security extras**: sandboxing the recorded program or VM replay of untrusted recordings (`airlean analyze --untrusted` already sandboxes the Apple Metal toolchain with Seatbelt when analysing untrusted recordings).
- **Formats**: a new binary container, writing legacy recording formats, or upgrading recordings
  in place.
