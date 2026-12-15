# Roadmap

## What AIRLean does today

AIRLean records the Metal compute launches of an unchanged program (MLX, PyTorch MPS,
llama.cpp/ggml or any other Metal user) and checks them three ways: a replay on the GPU under
Metal's shader validation layer, an evaluator for the compiled AIR that finds out-of-bounds
accesses, races, uninitialised reads, integer overflow and barrier divergence, and a
differential fuzzer that compares library operations with float64 references. Every CONFIRMED
and DEFINITE verdict is decided by a Lean 4 executable built from the proofs; anything no Lean
checker confirms is SUSPECT, and a launch the tool could not check is listed as such rather than
reported clean. [README.md](README.md) shows how to run it, [docs/lean.md](docs/lean.md) what
is proved, and [BUGS.md](BUGS.md) what it has found.

The items below are planned, not promised. The rule that decides their order is the tool's one
promise: no change may make a false CONFIRMED or DEFINITE finding, or a false clean run.

## Proofs and the trust base

The theorems are about the Lean model; [docs/lean.md](docs/lean.md), section "Not done", lists
what is tested but not proved. Planned:

- **Finder and monitor beyond the scalar rules.** Prove the vector, aggregate and memory
  shadows, the run loop and the access sets, which differential tests cover today.
- **The evaluator as the model.** Build the noninterference model's semantics from the
  evaluator itself, so the link between them is a theorem, not a test.
- **Stage C.** Prove the translation of `int-overflow` claims with unknown values in private
  memory or vectors into the formulas `symbcheck` checks.
- **Scheduler links.** Connect the Lean scheduler to the atomics, SIMD-phase and grid proofs
  (`Atomics.lean`, `SimdPhases.lean`, `Grid.lean`).
- **Fuzz error bounds.** Prove the bounds still checked only numerically: the `addmm` epilogue,
  masked and quantized products, per-element ulp models, attention and rope.
- **A per-finding trust record** (`details.trust`): which theorems and assumptions a verdict
  rests on.

## Fewer "cannot check" and SUSPECT verdicts

- **Fences and ordered atomics** (Metal release/acquire) in the race judge; relaxed atomics are
  judged today.
- **A spin-wait released by a later threadgroup**: needs a recorded bound on how many
  threadgroups are resident at once.
- **Approximate math**: precise fp32 `exp`, `log`, `sin`, `cos`, `tan`, `tanh` and `pow` (no
  measured table fits them yet), the replay's conversion to half or bfloat16, and fast fp32
  division where the reciprocal table is not measured.
- **Metal 4 tensor operations**: a Lean decider for `tensor-op` findings (preview today).
- **Nondeterministic fuzz results**: replay a SUSPECT fuzz case under the recorder so the
  evaluator can confirm the race or uninitialised read behind it.
- **Inductor mismatches**: run the AIR differential replay (stage D) on the generated kernels
  of a functional mismatch, so a wrong value from the kernel can be confirmed.

## Recording more of Metal

- **Indirect command buffers**: a Metal 4 `executeCommandsInBuffer:indirectBuffer:` (an
  "unsupported" note today), and narrowing an unordered Metal 4 indirect-argument copy with
  the AIR.
- **Metal 4 ordering**: queue barriers, fences and events between command buffers, which the
  recorder does not follow yet.
- **Visible functions**: a `[[visible]]` function chosen at run time, tables reached through an
  argument buffer or built from handles the recorder did not see, and dynamic libraries of
  unknown provenance.
- **Textures**: contents of textures other than 2D textures made from a bound buffer.
- **Recorder internals**: an off-thread writer, and recorded outputs used as an oracle.
- **Host races**: the recorder side of the guard mode for CPU writes to buffers the GPU uses
  (the analyser exists).

## Detection

- **Coverage-guided fuzzing**: feed kernels and function constants that no case reached back
  into case generation, and harvest case lists from the MLX, PyTorch and ggml test suites.
- **More oracles**: adjoint and knob differentials, math-mode differential replay, a per-op
  accuracy map, magnitude fills for ggml.
- **Static checks**: pipeline-resource and name-closure audits, a host narrowing audit,
  complete runs triggered by aliasing, symbolic footprint summaries.
- **New bug classes**: uninitialised heap reads across dispatches, API-contract checks, and
  output-never-written outside the fuzzer.
- **`oob-tensor` for MLX and ggml**: tensor extents are recorded for PyTorch only (ggml programs
  can declare them through the API).
- **Verifiable verdicts**: a GPU-witnessed faulting address through an instrumented replay, and
  a conformance ledger for the AIR intrinsics.
- **Precision**: a cross-library majority as a triage aid for `precision-loss`.

## Reports, integrations and targets

- **Source lines for shipped metallibs** through an aligned debug rebuild.
- **Apple code**: an automated repro bundle for Apple bugs and an owner oracle for MPSGraph.
- **Linking the recorder** into a C, C++ or Swift test binary (`@rpath`), without `airlean env`.
- **More targets**: stable-diffusion.cpp, candle, mlx-swift, Core ML; later WebGPU through
  Dawn or wgpu.
- **Smaller items**: shell completion, a contributor tour of the code.
- **A plugin API**, once the core interface has stabilized after 1.0 and concrete extension points
  emerge from users.

## Continuous hunting and evaluation

- **Hunting on new releases**: change-directed hunting, OSV commit ranges, and bisection beyond
  PyTorch nightlies.
- **Version differential**: re-run the fuzz calibration on each new release.
- **Benchmarks**: a prospective set frozen at release, an external labelled suite, a workload
  sweep that gives a false-positive rate per 1,000 analysed launches, AIR mutation of real
  kernels (not only generated ones), a ggml recording path in the bench, and a second machine.
- **Speed**: faster evaluation of one large launch, for example by running its threadgroups in
  parallel or evaluating equivalent threadgroups once.

## Not planned

Out of scope for now (would require strong new evidence to revisit):

- **Semantics**: translation validation of Apple's back end, a reverse-engineered GPU ISA,
  formal verification of the Python code, and mutation testing of AIRLean's Python.
- **Apple internals**: value bugs inside MPS kernels, MPS function constants, Espresso, MPSImage,
  ray tracing, Core Image, and the ANE. MPS launches are replayed on the GPU and capped at SUSPECT.
- **GPU-encoded indirect commands**: `MTLIndirectComputeCommand` exposes setters only, so
  commands encoded on the GPU cannot be read back; they remain reported as "cannot check".
- **Targets**: jax-metal, Taichi, ONNX Runtime, and Chrome WebGPU; GPU families other than Apple
  silicon; older macOS releases.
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
- **Host code**: races and use-after-free in host C++ (use TSan or ASan); Metal API lifetime
  misuse is checked.

Ideas and pull requests are welcome; [CONTRIBUTING.md](CONTRIBUTING.md) says how to start.
