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
11. False-positive regression tests run through the production Lean finder.
12. Published benchmark numbers are reproducible from a commit in the public repository.

## Safety net and measurement

- **Nightly `leandiff` regression**: run full `leandiff` collection and comparison in scheduled
  nightly jobs with tightened bounds (`tests/test_regression_fp.py`, `test_sem_kernels.py` and
  `test_sem_ir.py` run on both `sem_ref` and `airlean.leanstageb` today).
- **Release and sanitizer gates**: require preflight before publishing in `release.yml`, add a
  version-sync test across `pyproject.toml`, `CITATION.cff` and `CHANGELOG.md`, add TSan builds
  and multithreaded stress tests to `scripts/sanitize_recorder.sh`, and switch
  `tests/skip_baseline.json` from counts to named skips with GPU flip-rate reporting.
- **Parallel-TG sequential recheck & untested-hardware cap**: sequentially recheck parallel-TG
  DEFINITE verdicts in `LeanEval.lean` until parallel-TG soundness is proved; cap findings that
  rest on MEASURED hardware facts at SUSPECT on builds outside `doctor.TESTED` (later lifted
  per-fact by `doctor --probes`).
- **Measurement baseline**: per-reason witness-replay counts (`cannot check` / `no checker`),
  throughput/RSS in `scripts/ledger.py`, committed stage B support ledger, cross-oracle
  disagreement ledger, and regenerated public benchmark/FP-sweep results from a public commit.

## Proofs and the trust base

The theorems are about the Lean model; [docs/lean.md](docs/lean.md), section "Not done", lists
what is tested but not proved. Planned:

- **Remaining monitor and finder pieces.** Extend the proofs beyond vector, aggregate, `mfast`,
  flat `MemSh`/`loadSh`/`storeSh`/`callWrites`, `CollSh`, `ashr`, direct-mode access sets and
  `runTgStep` to cover executable root/may-write tables, calls and frames, `MemSh` overlay and
  parallel-TG access-set log modes, `fnext`, `RaceDet` and end-to-end `mstep` induction.
- **The evaluator as the model beyond one function.** Extend `Sem/EvalModel.lean` (which proves
  single-function, private-memory simulation and `bitsMon` noninterference directly over `Eval`
  and `Concrete.ops`) to calls, allocas and shared memory.
- **Stage C.** Prove the translation of `int-overflow` claims with unknown values in private
  memory or vectors into the formulas `symbcheck` checks.
- **Scheduler links.** Connect the Lean scheduler to the atomics, SIMD-phase and grid proofs
  (`Atomics.lean`, `SimdPhases.lean`, `Grid.lean`).
- **Fuzz error bounds.** Prove the bounds still checked only numerically: the `addmm` epilogue,
  masked and quantized products, per-element ulp models, attention and rope.
- **Sealed verdicts, AIR provenance and full certification**: sealed per-verdict Lean decision
  records, bitcode-hash AIR provenance binding, thin executable roots, `airlean verify` coverage
  across all deciders (`hazardcheck`, `apicheck`, `fuzzcheck`, `observed`, `overflowcheck`),
  `details.trust`, `lean4checker` in CI, binary sha256 wheel stamps, removing `partial` from
  decision paths, `Rec/Sha256.lean` verification, rule-id coverage and adversarial soak tests,
  direct `airparse --json` vs `llvmlite` checks, Lean verdict mutants, and retiring `tests/sem_ref`.

## Fewer "cannot check" and SUSPECT verdicts

- **Snapshot fairness & budgets**: fair per-signature snapshot allocation, keeping snapshots for
  data-dependent kernels, re-recording generated-byte SUSPECT signatures, buffer-aligned chunks,
  content-addressed input store with memory-aware worker counts, dynamic core redistribution
  across launches, lifting the 4096 threadgroup cap, targeted access-set runs for race pairs,
  `--budget` with per-stage progress, resumable analysis (`analyze --resume`), and Apple-launch
  stage A input chaining.
- **Fences and ordered atomics** (Metal release/acquire) in the race judge; relaxed atomics are
  judged today.
- **A spin-wait released by a later threadgroup**: needs a recorded bound on how many
  threadgroups are resident at once.
- **Evaluator coverage**: measured exact `fract`/`mix`/`sign`, bitwise NaN/`-0` float
  compare-exchange, unbound buffer-index rules, vector `extract_bits`/`insert_bits` and
  `*.with.overflow`, approximate geometry/packing builtins, and preview checker graduation.
- **Approximate math**: precise fp32 `exp`, `log`, `sin`, `cos`, `tan`, `tanh` and `pow` (no
  measured table fits them yet), the replay's conversion to half or bfloat16, and fast fp32
  division where the reciprocal table is not measured.
- **Metal 4 tensor operations**: unmodelled tensor intrinsics (`slice`, `get_data_pointer`,
  `get_descriptor_size`) and value-dependent faults past unmeasured cooperative layouts or
  non-exact type combinations (`airlean-check` replays `matmul2d`, `convolution2d`,
  `tensor-op-scope` and `tensor-op-uniform` today).
- **Nondeterministic fuzz results**: replay a SUSPECT fuzz case under the recorder so the
  evaluator can confirm the race or uninitialised read behind it.
- **Inductor and MLX JIT mismatches**: route functional harness candidates through the fuzz
  triage gate (`3/3`, CPU, fresh process, `verdictcheck`) and run stage D on generated kernels.

## Recording more of Metal

- **Indirect command buffers**: Metal 4 `executeCommandsInBuffer:indirectBuffer:` is recorded when
  the range is host-visible; GPU-written ranges remain unsupported, and narrowing an unordered
  Metal 4 indirect-argument copy with the AIR is planned.
- **Build failures, crashes and GPU errors**: record nil library/function/pipeline build errors,
  write crash/interrupt exit records (`SIGABRT`/`SIGSEGV`/`SIGBUS`/`SIGINT`/`SIGHUP`), opt-in
  `EncoderExecutionStatus` GPU error attribution, hardened-runtime `record --resign-copy`,
  long-running server segment rotation (`mtlrec_rotate`), `airlean rec pack`, recording JSON
  Schema, and documenting/detecting out-of-process GPU work.
- **Visible functions**: a `[[visible]]` function chosen at run time, tables reached through an
  argument buffer or built from handles the recorder did not see, and dynamic libraries of
  unknown provenance.
- **Textures**: contents of textures other than 2D textures made from a bound buffer.
- **Recorder internals**: an off-thread writer, and using `MTLREC_AFTER` completion snapshots as
  an oracle (recording them is implemented today).
- **Host races**: the recorder side of the guard mode for CPU writes to buffers the GPU uses
  (the analyser exists).

## Detection

- **Value-bug oracles & fuzzer**: tighter dedup buckets, view/rank and dtype-promotion grammars,
  exhaustive fp16/bf16 sweeps, call-order cache-state oracle, aliasing/in-place relations,
  universal minimiser, recorded-op noninterference and layout checks, budgeted default `--diffexec`,
  Lean references for value-moving ops and documented NaN/Inf special values, per-op CPU
  comparison inside `check`, identity-sentinel lint + variant queries, custom/JIT kernel identity
  checks, argument-blob size lint, input-controllability labelling, extended exact `intify`,
  random-op invariants, fused-graph/optimizer generators, and ggml CPU-vs-Metal bisection and
  hyperparameter sweeps.
- **Coverage-guided fuzzing**: feed kernels and function constants that no case reached back
  into case generation, and harvest case lists from the MLX, PyTorch and ggml test suites.
- **More oracles**: adjoint and knob differentials, math-mode differential replay, a per-op
  accuracy map, magnitude fills for ggml.
- **Static checks**: pipeline-resource and name-closure audits, a host narrowing audit,
  complete runs triggered by aliasing, symbolic footprint summaries.
- **New bug classes**: uninitialised heap reads across dispatches, API-contract checks, and
  output-never-written outside the fuzzer.
- **`oob-tensor` for MLX and ggml**: automatic tensor extents are recorded for PyTorch; MLX
  `mx.fast.metal_kernel` arguments (`kernel-arg`) and user annotations (`annotation`) are
  supported today, while general MLX and ggml tensor extents remain planned.
- **Verifiable verdicts**: a GPU-witnessed faulting address through an instrumented replay, and
  a conformance ledger for the AIR intrinsics.
- **Precision**: a cross-library majority as a triage aid for `precision-loss`.

## Reports, integrations and targets

- **First-run ergonomics**: actionable `next:` commands with seq/fingerprint on findings, per-reason
  remediation hints in coverage output, wheel-first install (`doctor`/`demo`/`selftest` from a
  wheel), grouped SUSPECT families, default dismissal of proved benign races, suppression expiry
  and unused-rule warnings, SARIF CWE + `security-severity`, `airlean report-fp`, `NO_COLOR`,
  validation-blindspot coverage notes, and documented support policy.
- **Developer workflow**: full-project `airlean kernel` (`-I`, `-D`, function constants,
  `.metallib`, launch specs, `--watch`), `airlean diff`, standalone HTML reports, `doctor --json`,
  `explain --json`, batch `kernel` API, expanded repro bundles, GitHub Action `@v1`, self-hosted
  runner workflow/security guide, native & upstream test-suite recipes, cookbooks/FAQ, supply-chain
  lockfiles/checksums/attestations, and an OSV known-bug feed.
- **Source lines for shipped metallibs** through an aligned debug rebuild.
- **Apple code**: an automated repro bundle for Apple bugs and an owner oracle for MPSGraph.
- **Linking the recorder** into a C, C++ or Swift test binary (`@rpath`), without `airlean env`.
- **More targets**: stable-diffusion.cpp, ExecuTorch Metal, candle, tinygrad, Ollama MLX runner,
  mlx-swift, Core ML; later WebGPU through Dawn or wgpu.
- **Smaller items**: shell completion, a contributor tour of the code.
- **A plugin API**, once the core interface has stabilized after 1.0 and concrete extension points
  emerge from users.

## Continuous hunting and evaluation

- **Hardware drift & driver bugs**: `research/run_probes.py` drift comparison against
  `research/results.json`, driver-bug probes (KosmicKrisp workarounds), and community probe/platform
  report templates.
- **Hunting on new releases**: change-directed hunting, OSV commit ranges, and bisection beyond
  PyTorch nightlies.
- **Version differential**: `scripts/fuzz_versions.py` re-runs repros across venvs today;
  re-running the fuzz calibration on each new release remains planned.
- **Benchmarks**: a prospective set frozen at release, an external labelled suite, a workload
  sweep that gives a false-positive rate per 1,000 analysed launches, AIR mutation of real
  kernels (not only generated ones), a ggml recording path in the bench, and a second machine.
- **Speed**: evaluating equivalent threadgroups once on large launches (parallel threadgroup
  evaluation is implemented today).
- **Long-term and other hardware**: remaining witness-replay kinds, spec-ULP interval math,
  OpenMM/CubeCL/MNN targets, streaming analysis and deeper stage C/prove work follow after 1.0;
  multi-chip math tables and cross-chip replay run on a separate hardware track as other Apple
  silicon machines become available.

## Not planned

Out of scope for now (would require strong new evidence to revisit):

- **Semantics**: translation validation of Apple's back end, a reverse-engineered GPU ISA,
  formal verification of the Python code, and mutation testing of AIRLean's Python.
- **Graphics & private Apple intrinsics**: render, vertex, fragment, mesh and tile shaders
  (including `discard`), and Apple-private intrinsics (`llvm.agx3.*`).
- **Apple internals**: value bugs inside MPS kernels, MPS function constants, Espresso, MPSImage,
  ray tracing, Core Image, and the ANE. MPS launches are replayed on the GPU and capped at SUSPECT.
- **GPU-encoded indirect commands**: `MTLIndirectComputeCommand` exposes setters only, so
  commands encoded on the GPU cannot be read back; they remain reported as "cannot check".
- **Targets & environments**: jax-metal, Taichi, ONNX Runtime, and Chrome WebGPU; GPU families
  other than Apple silicon; older macOS releases; iOS Simulator, Mac Catalyst and Rosetta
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
- **Host code**: races and use-after-free in host C++ (use TSan or ASan); Metal API lifetime
  misuse is checked.

Ideas and pull requests are welcome; [CONTRIBUTING.md](CONTRIBUTING.md) says how to start.
