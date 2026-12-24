# Architecture

AIRLean finds bugs across Apple Metal GPU workloads — both ML frameworks (MLX, PyTorch MPS,
llama.cpp/ggml, tinygrad, candle) and general Apple Metal shaders and pipelines (standalone
`.metal`/`.metallib`, graphics/mesh/quad-uniformity, raytracing BLAS/TLAS/IFT/LBVH,
video/IOSurface NV12/P010, DSP/FFT, parallel sort/scan/histogram, WebGPU/Naga/Tint translated AIR,
crypto constant-time, Metal 4 `MTL4MachineLearningCommandEncoder`/`MTL4CommandAllocator`, bindless
`MTLArgumentEncoder [[id(N)]]`/`MTLResidencySet`, and hardware weak-memory litmus tests) — as real
programs launch them; a CONFIRMED or DEFINITE finding is intended to be a real bug (subject to the
trust base and hardware profiles). This page is for contributors: the goals, how a run flows
through the modules, what Python does and what Lean decides, the semantics stage B uses, the design
decisions, the trust base and the known risks.

- [Goals and non-goals](#goals-and-non-goals)
- [Python searches, Lean decides](#python-searches-lean-decides)
- [Data flow of a run](#data-flow-of-a-run) and [Module map](#module-map)
- [Stage B semantics in brief](#stage-b-semantics-in-brief) and [Not supported](#not-supported-reported-as-not-analysed)
- [Design decisions](#design-decisions) and [Background](#background)
- [Trust base](#trust-base), [Validation of the tool](#validation-of-the-tool), and [Risks and open problems](#risks-and-open-problems)

![AIRLean architecture pipeline](assets/pipeline.svg)

## Goals and non-goals

Goals:
1. Catch real defects across Apple Metal compute kernels, graphics/mesh render pipelines,
   ray-tracing dispatches, Metal 4 / bindless workflows, and translated WebGPU/Vulkan AIR
   ([BUGS.md](../BUGS.md) is the yardstick).
2. Analyse kernels as shipped, without changing their sources or the program that launches
   them.
3. No false positives at strong tiers: a CONFIRMED or DEFINITE finding is intended to be a real bug (subject to the trust base and hardware profiles)
   ([findings.md](findings.md)).
4. Show that it works by finding upstream-fixed bugs unaided on the versions before the fix,
   and showing that the finding disappears with the fixed kernel.

Non-goals: bit-exact texture filtering (`sample`/`gather`), Stage B concrete evaluation of custom
ray-tracing user payload pointers (while `Hazard/AccelOrder.lean` checks BLAS/TLAS/IFT/scratch
ordering), Metal 4 render-encoder replay, and tile shaders; verifying kernel generators
(MLX `mx.compile`, PyTorch Inductor) as such, rather than the kernels a program generates and
launches; proving Apple's AIR-to-machine-code compiler correct (differential testing checks
it: stage D, compiler triangulation, and the random kernels of [apple-gpu.md](apple-gpu.md) 4.11).

## Python searches, Lean decides

Python records the program, finds candidate findings, runs the GPU and gathers observations.
`lean/lakefile.toml` builds two multicall Lean 4 binaries:

- **`airlean-bin`** (built by default and bundled in the macOS arm64 wheel) dispatches **15
  compiled subcommands**: the **13** runtime deciders in `airlean.lean.exe.EXES` (checked by
  `airlean/lean/exe.py` and exposed via POSIX shims — including **`wavecheck`**, which hosts **57**
  compiled persistent JSON-RPC ops covering all Waves 1–9 at ~0.1 ms warm latency with zero
  `lake env lean --stdin` in production; 8 subcommands write verdict seal records to
  `AIRLEAN_SEAL_LOG`), plus `metallibparse` and **`nativecli`** (`report-lint`, `verify-receipt`,
  `diff`, `metal-info`, `metallib-audit`, `wavecheck`).
- **`airlean-test`** dispatches **13** auxiliary test/diagnostic subcommands, including
  **`native-suite`** (20 compiled native Lean test suites running in ~0.2 s CPU).

Runtime `*Defs` / `*Core` / `*Keys` modules decouple heavy proof modules from `airlean-bin`'s
transitive closure (cutting theorems pulled into `airlean-bin` by ~50%, `2,765 → 1,390`, keeping
`FloatProof*`, `TaintNIFull`, `CmdOrderFastComplete`, `RelSim`, and `LoopSummary` proofs out of
the binary build) and split heavy proof modules (`ExecSemExt`, `SimdSem`, `MemShadowSound`) for
multi-core `lake build`. All OS/Metal FFI for the Python-free native CLI lives strictly outside
Lean's TCB in the standalone Objective-C executable `lean/ffi/metal_host.m` (`--info`, `--run`,
and zero-Python `--record <out-dir> -- <cmd...>`), called only over `IO.Process` JSON.

Every CONFIRMED or DEFINITE finding is decided by one of the `airlean-bin` Lean 4 subcommands
(`coveragecheck` counts coverage; `proveCheck` decides `airlean prove`; `wavecheck` decides Wave
1–9 audits, gates, and hardware litmus verdicts). There is no Python form
of those rules and no switch: a finding no executable decides is SUSPECT, and a missing or stale
executable stops the run with exit 4 ([usage.md#exit-codes](usage.md#exit-codes)). Every `run_pipeline` run and
every non-pipeline confirmation path (including `large-stride`, `targets.triage`, `ggml_audit`,
`random-ops`, `layout-mismatch`, `bench.run_fixture`, `export.interpreter`, `explain`,
`fuzz.runner`, `fuzz.cross_framework`, and `fuzz.driver`) verifies verdict seal records
(`AIRLEAN_SEAL_LOG`, `Verdict/Seal.lean`) so forged or unsealed CONFIRMED/DEFINITE findings are
rejected before returning. Stage B's search itself also runs in Lean (`leaneval`). The deciders,
what each rests on and what is proved are in [lean.md](lean.md#what-lean-decides); the table of
executables is in [lean/README.md](../lean/README.md).

## Data flow of a run

`airlean check PROGRAM` records, then analyses; `airlean analyze REC` analyses a recording.
Both go through `analyze.run_pipeline`.

```
 program (MLX, PyTorch, ...)
      |  DYLD_INSERT_LIBRARIES
      v
 recorder: airlean/record/interpose.m (built and injected by record/recorder.py)
      |  <rec>.jsonl          one line per dispatch: kernel, code origin, grid, bindings,
      |                       snapshots, setBytes, function constants
      |  <rec>.meta.jsonl     process start and end, library manifest, notes, tensor extents,
      |                       ML dispatches and execution failures
      |  <rec>.events.jsonl   ordering trace: command buffers, encoders, barriers, fences,
      |                       events, blits, commits, completions, host waits, releases
      |  <rec>.gpu.jsonl      GPU-side buffer snapshots (copied before dispatch),
      |                       indirect argument copies, and ICB range snapshots
      |  <rec>.blobs          content-addressed binary blob-store file (referenced from dispatch lines)
      |  <rec>.after.jsonl    optional post-execution output buffers (when enabled)
      |  libs/                captured runtime MSL sources, options and copied metallibs
      v
 airlean/record/reader.py (the one reader) -> Dispatch objects (dispatch.py)
      |
      v
 analyze.analyze_dispatches, per selected launch:
      +--> stage A: GPU replay (airlean/gpu/check.py, airlean/gpu/runner.py, raytrace.py, render_replay.py)
      |      - out-of-bounds accesses, stack overflows, and tensor-alignment faults through Metal's
      |        shader validation layer
      |      - offscreen render replay (render_replay.py) for vertex/fragment/mesh/object draws
      |      - hardware MTLAccelerationStructure reconstruction (raytrace.py; motion accel stays
      |        inexact/SUSPECT) and optional SUSPECT-only hit-guided ray fuzzing
      |      - outputs of earlier dispatches of a command buffer chained into later inputs,
      |        through the blit copies and fills of the events file (and GPU-written ICBs)
      |      - repeated runs with identical inputs expose nondeterminism
      |      - Apple code: sentinel guards after its buffers (SUSPECT only)
      |      - the reconstructed inputs are handed to stage B
      |      - validation replays run in reused worker processes (half the cores, at most 8)
      +--> stage B: pipeline.analyze_dispatch
      |      - AIR taken from the shipped metallib or compiled from the captured source
      |        (pipeline.ll_for_dispatch, air/compile.py, air/link.py); never recompiled from library sources
      |      - launch checks (pipeline.check_launch) and the float-CAS lint (air/lint.py)
      |      - the launch runs in Lean (airlean/lean/stageb.py -> leaneval): Lean parses what the kernel
      |        uses of the .ll, sets up memory, runs the sampled threadgroups with the taint
      |        monitor and reports findings with the monitor's tiers
      |      - monitorcheck (airlean/lean/monitor.py) decides the DEFINITEs when the finder's run was not
      |        the monitor's alone
      |      - multi-fill re-runs of launches that read generated bytes (airlean.lean.stageb.multi_fill)
      |      - a launch Lean does not take is "not analysed", with its reason
      +--> optional stage C (--symbolic): symb/ asks leaneval --symb for all threads of a
             launch stage B did not run whole; leaneval checks the CaDiCaL LRAT proof in-process
             (term-table / SVal / AMem.cut / undef-use translation soundness in Symb/TabSound.lean)
      |
      +--> benign race dismissal (analyze.dismiss_benign_races, Model/BenignRaces.lean)
      +--> optional --triage (analyze.triage_suspects)
      +--> with the GPU (always): out-of-bounds accesses past a buffer confirmed by a neighbour
      |    fill (analyze.confirm_by_fill, preview)
      +--> airlean-check (verify.lean_replay) replays the witness threadgroup of every stage B
      |    fault, race (including fence and ordered-atomic races via Check/SyncRace.lean), and
      |    other replayable finding; witness-replay certificates seal DEFINITE only (decider
      |    certificates dispatched via DeciderCert.checkWithSeal can emit CONFIRMED); one it
      |    cannot confirm becomes SUSPECT
      +--> Apple cap (pipeline.cap_apple), findings.guard_tiers, DEFINITE OOB controllability
      |    labels (controllability.py), and cross-oracle disagreement tracking
      +--> covcheck.py -> coveragecheck counts the coverage block, --require-coverage,
      |    and kernel coverage support
      v
 inter-dispatch checks (hazard/, on the events file): dispatch races, host races, launch
      limits, GPU errors, unwritten reads; access sets from leaneval runs of every
      threadgroup; pairs and tiers decided by hazardcheck; GPU pair replays to confirm.
      Metal API rules (apicheck.py): use after free, concurrent use, and API validation,
      decided by apicheck
      v
 caps and gates (pipeline.cap_apple, findings.cap_untested, findings.gate_preview)
      +--> stage D (diffexec.py): budgeted default sample (4 launches, 15 s) or full with
      |    --diffexec: GPU output vs leaneval's reference run
      +--> optional --precision (precision.py, airlean/lean/nan.py)
      +--> non-resident promotion (apicheck.promote_residency), followed by
      |    _replay_late_findings (both hazard-sem races and promoted api-residency
      |    DEFINITE/CONFIRMED findings are witness-replayed and sealed by airlean-check via replayed)
      +--> optional --live-validation (live.py): the program again under shader and API
      |    validation, for launches stage A cannot replay
      +--> whole-run checks: build failures (buildfail.py), custom/JIT kernel identity
      |    (kernelid.py), and CPU-vs-GPU op checks (opcheck.py)
      v
 caps and gates again (cap_apple, cap_untested, gate_preview), findings.guard_tiers,
 seal.verify_seals, label_owners, label_known (verdictcheck), and _fill_lean_reason_counts;
 output.py (and airlean/report/html.py) writes text, JSON, SARIF, JUnit, Markdown, HTML,
 GitHub, Xcode and suppression files
```

Outside `check` and `analyze`, Lean also decides `airlean nan-origin` and `analyze --precision`
(`nancheck`), `airlean dev fuzz` (`fuzzcheck` and the fuzz gate of `verdictcheck`),
`python -m airlean.checks.overflow` (`overflowcheck`), `airlean prove` (`proveCheck`), and
`airlean metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`,
`check-batch-invariant`, `verify-opt` extensions, `kernel --abi-schema`, and `--target-profile`
(`wavecheck`).

## Module map

Recording:

| Path | Role |
|---|---|
| `airlean/record/interpose.m` | Objective-C dylib. Swizzles the methods of the concrete device, library, compute/render/mesh pipeline, encoder (compute, render, acceleration-structure, blit, Metal 4 ML) and command buffer classes. Records runtime-compiled sources, metallib paths, function constants, bindings and snapshots, acceleration-structure builds, dispatch/draw sizes, and the ordering trace ([recording-format.md](recording-format.md#events-lines)). Marks a snapshot invalid when an earlier dispatch of a command buffer that has not completed may have written the buffer, or while the command buffer waits for an event not yet signalled. Follows indirect command buffers (both CPU-encoded and GPU-written `icb_exec`). |
| `airlean/record/recorder.py` | Builds the dylib (`out/cache/record/`), injects it, runs the program. |
| `airlean/record/pyhook/` | `sitecustomize.py` (with helper `_airlean_site.py`) for recorded Python processes: reports PyTorch MPS tensor extents (`_airlean_torch_extents.py`) and MLX `mx.fast.metal_kernel` extents, inline sources, and `mx.eval`/`array.item` attribution (`_airlean_mlx_kernels.py`). Self-contained; never imports `airlean`. |
| `airlean/record/replay.py` | Recorder self-test: replays a recording and compares with what the library produced. |
| `airlean/record/reader.py` | The one reader of a recording's files. Unknown keys are kept, a torn last line is dropped with a warning, gaps are named; any other bad line, a newer major `format_version`, or an unknown required feature stops the run (exit 4). |
| `airlean/dispatch.py` | `Dispatch`, `BufferBinding` and `Finding`, the tiers. |
| `airlean/record/validate.py`, `airlean/engine/sandbox.py` | `airlean rec` (`info`, `validate`, `rotate`, `pack`, `unpack`); `analyze --untrusted`. |

Analysis:

| Path | Role |
|---|---|
| `airlean/analyze.py` | The pipeline of every entry point (`run_pipeline`), the worker pool, the merge, the coverage block. |
| `airlean/engine/pipeline.py` | Locates each kernel's AIR (shipped metallib, captured source, AIR index), launch checks, Apple-code caps, one launch's stage B. |
| `airlean/gpu/check.py`, `airlean/gpu/runner.py` | Stage A: chained replay (including GPU-written ICBs), validation-message parsing, nondeterminism check. `runner.py` runs one dispatch on the GPU through PyObjC and is the protocol of every GPU worker process. |
| `airlean/gpu/raytrace.py`, `airlean/gpu/render_replay.py` | Stage A hardware `MTLAccelerationStructure` reconstruction / software ray-geometry candidate generation / SUSPECT-only hit-guided ray fuzzing (`raytrace.py`), and offscreen render replay for vertex/fragment/mesh/object draws (`render_replay.py`). |
| `airlean/gpu/mathtab.py`, `airlean/gpu/fastdiv.py` | The GPU's math tables and fast fp32 reciprocal, measured once on the running GPU, cached under `out/cache/` and passed to the Lean executables (`--math`, `--rcp`; `verify.py::_verified_rcp_file` gates `--rcp` for `airlean-check` on verified `allows_measured_tags && fp32_ftz` profiles). |
| `airlean/lean/stageb.py` | Stage B on the Lean finder (`leaneval`): writes the launch, reads the answer, words the messages; the multi-fill re-runs. |
| `airlean/engine/sampling.py`, `airlean/engine/runopts.py`, `airlean/lean/findtext.py` | Stage B's threadgroup sample; the run options and result (plain data); the message texts the finder and the test reference share. |
| `airlean/lean/monitor.py` | Writes a launch as a launch directory and asks `monitorcheck` for the tiers of its DEFINITE findings. |
| `airlean/engine/verify.py` | Witness certificates (`--witness`, `airlean verify`) and the witness replay of stage B findings by `airlean-check` (including persistent `airlean-check --serve` mode with per-request `rcp` and limit overrides). |
| `airlean/symb/` | Stage C's drivers: Lean searches and proves (`leaneval --symb`); Python writes the launch and turns the answer into findings. `bv.py` holds the terms size-mode contracts are written in, and `solver.py` holds reference solver helpers and constants ([analyses.md#symbolic-mode](analyses.md#symbolic-execution-stage-c-airleansymb)). |
| `airlean/gpu/diffexec.py` | Stage D: the GPU's output against Lean's reference run on the same AIR (`gpu-interp-mismatch`). |
| `airlean/hazard/` | Inter-dispatch checks on the events file. `trace` (the events model), `lean` (asks `hazardcheck`, which builds the ordering, enumerates the unordered pairs and decides every tier), `access` (access sets from `leaneval`, conflicts), `bindings` (binding modes from the AIR), `races`, `host`, `launch`, `gpu_error`, `unwritten`, `order` (`Pair` dataclass shared by the ordering and performance notes), `replay` (GPU confirmation in a worker process). |
| `airlean/hazard/apicheck.py`, `airlean/gpu/live.py` | Metal API findings from the events and the API validation layer, decided by `apicheck` (`lean/Cmd/ApiCheck.lean`); the live validation run. |
| `airlean/air/compile.py`, `airlean/air/link.py`, `airlean/air/lint.py`, `airlean/air/matrix.py` | `xcrun metal` wrapper (MSL to `.ll`, one function's AIR out of a metallib, `.ll` back to a metallib); visible/linked function and dynamic-library AIR stitching (`linked_ll_for_dispatch`); the float-CAS lint, barrier-uniformity leads, and sentinel leads (`sentinel_leads`), decided by `verdictcheck`; MSL version/SDK/fast-math compile matrix (exports failures via `verdictcheck` `build-fail`). |
| `airlean/lean/airinfo.py` | What a kernel's AIR declares, asked of `verdictcheck`. Python parses no AIR for verdicts or semantics (helper extraction remains in `air/link.py` and `air/compile.py` for linking/compilation). |
| `airlean/lean/verdict.py`, `airlean/lean/wavecheck.py`, `airlean/lean/observed.py`, `airlean/lean/seal.py` | Requests to `verdictcheck` (tier guards, preview gate, known-bug labels, stage A/D tiers, selections, CONFIRMED verdicts from GPU observations, and per-run `AIRLEAN_SEAL_LOG` verification) and `wavecheck` (`airlean-bin wavecheck`: 57 persistent JSON-RPC ops covering Waves 1–9). |
| `airlean/checks/buildfail.py`, `airlean/checks/kernelid.py`, `airlean/gpu/opcheck.py`, `airlean/gpu/batch_invariant.py` | Kernel build-failure checks, custom/JIT kernel identity verification, CPU-vs-GPU op checking, and batch-size invariance comparison (`airlean check-batch-invariant`). |
| `airlean/checks/metallib_audit.py`, `airlean/checks/opt.py`, `airlean/checks/{opt_trace,cpu_ref,dual_ad,abi,tg_sweep,verify_det,webgpu_gate,const_time,air_reduce,auto_blame}.py` | Whole-archive `.metallib` audit, `verify-opt` (with trace anti-cheat, sandboxed CPU reference oracle, forward-mode dual-AD, automatic `fp_extract`, and structured `repair_hints`), host-ABI layout check, threadgroup-size sweep, determinism certification, WebGPU admission gate, constant-time non-interference, AIR backward slicing, and minimal-blame diagnostics (all decided by `airlean-bin wavecheck`). |
| `airlean/checks/controllability.py`, `airlean/gpu/noninterference.py`, `airlean/record/rerecord.py` | Primitive and input-controllability labels for DEFINITE OOB findings, outside-view noninterference and layout-mismatch checks, and live re-recording helpers. |
| `airlean/engine/findings.py`, `airlean/engine/bugdb.py` | Tier guards, preview gate, grouping, advice, known-bug database loader and matcher. |
| `airlean/lean/covcheck.py` | The per-launch facts of the coverage block, counted by `coveragecheck`. |
| `airlean/checks/nan.py`, `airlean/checks/precision.py`, `airlean/lean/nan.py` | `airlean nan-origin` and `analyze --precision`; their searches run in `leaneval --births` / `--precision` and `nancheck` decides. |
| `airlean/checks/overflow.py` | `python -m airlean.checks.overflow`: the 32-bit index overflow analysis, run by `overflowcheck` ([analyses.md#overflow](analyses.md#static-32-bit-address-overflow-analysis-airleanchecksoverflow)). |
| `airlean/checks/prove.py` | `airlean prove`: a kernel against a specification, decided by `proveCheck` ([analyses.md#prove-mode](analyses.md#prove-mode-airlean-prove)). |
| `airlean/lean/exe.py`, `airlean/lean/fuzzwire.py` | Finds each Lean subcommand and checks its host multicall binary (`airlean-bin` / `airlean-test`) is built from the current sources (`lake build --no-build`; in the wheel, SHA-256 hashes of the shipped sources, `airlean-bin`, and `libleanshared.dylib`); keeps one process per `(argv, seal_log, untrusted)` key per run. `fuzzwire.py` holds the shared `fuzzcheck` wire codec used by `gpu/opcheck.py` and `fuzz/`. |
| `airlean/engine/cache.py`, `airlean/engine/journal.py`, `airlean/record/pack.py` | Per-launch result cache, incremental analysis journal, and recording bundle pack/unpack (`airlean rec pack` / `airlean rec unpack`). |
| `airlean/hw/`, `airlean/gpu/canary.py`, `airlean/hazard/assumptions.py`, `airlean/tools/doctor.py` | Declarative Apple Silicon hardware profiles (`airlean/hw/profiles/*.json`, `registry.py`, synced into `Verdict/HwProfiles.lean` and `docs/compat.md`), MSL weak-memory litmus suite (`airlean/hw/litmus.py`), per-run self-checks (`canary.py`), measured-assumptions registry, and `airlean doctor`. |

Commands, integrations and evaluation:

| Path | Role |
|---|---|
| `airlean/cli/`, `airlean/tools/` | The `airlean` command (`parser.py`, `formatting.py`, `dev.py`, `init_cmd.py`, `watch.py`) and shipped user tool commands (`clean.py`, `doctor.py`, `report_fp.py`, `selftest.py`, `setup.py`). |
| `airlean/errors.py`, `airlean/report/output.py`, `airlean/report/html.py`, `airlean/engine/config.py` | Exit codes; text, JSON, SARIF, JUnit, Markdown, standalone HTML, GitHub, and Xcode output; `airlean.toml` and the suppression file. |
| `airlean/report/diff.py`, `airlean/engine/shard.py`, `airlean/record/stream.py`, `airlean/report/osv.py`, `airlean/report/diagnostics.py` | Findings diffing (`airlean diff`), sharded analysis and merging (`--shard`, `airlean merge`), rotated-segment streaming (`airlean stream`), OSV 1.6.0 export/check (`airlean osv`), and non-tiered operational diagnostics (`airlean diagnose`). |
| `airlean/checks/kernel.py`, `airlean/report/{export,bundle_run,explain,patch,perf}.py` | The commands `kernel`, `export` (with standalone `bundle_run.py`), `explain` (`--patch`), and `perf` (including `perf-occupancy` and `perf-simd-util`). |
| `airlean/api.py`, `airlean/client.py`, `airlean/pytest_plugin.py` | The Python API and the pytest plugin ([api.md](api.md)). |
| `airlean/fuzz/` | API-level differential fuzzer (float64 reference, boundary sizes, special values, non-contiguous views, minimisation, fresh-process repro); `driver.py` (`airlean dev fuzz`), `sanitize.py` (`airlean dev fuzzsan`). Its value verdicts are `fuzzcheck`'s. |
| `airlean/targets/` | Drivers for other targets (Inductor, MLX JIT, models) and the ggml audit. |
| `airlean/hunt/` | `airlean dev hunt`: library builds, fix verification, bisection, version differential. |
| `airlean/dev/` | Dev-only benchmarks (`bench.py`, `bench_hist.py`), kernel coverage (`coverage.py`), regression workloads (`workloads_*.py`), standalone repro helpers (`repro_*.py`), and `airlean dev` helpers (`facts.py`, `regress.py`, `suite.py`, `upstream.py`, `versions.py`; excluded from wheels; [benchmark.md](benchmark.md)). |
| `airlean/paths.py`, `airlean/engine/loadwait.py` | The output layout (`out/recordings`, `out/cache`, `out/results`); the load limit of long runs. |
| `lean/` | The proofs (`408` files under `lean/AIRLean/`, `469` `.lean` files total, `~311k` lines), the Lean model of AIR (parser with Naga/Tint empty `asm sideeffect "", ""()` support, binary `.metallib`/bitcode lifter, evaluator, threadgroup scheduler, taint monitor, recording reader, Wave 1–9 formal checkers and hardware litmus model), multicall binaries (`airlean-bin` incl. `WaveCheck` & `NativeCli`, `airlean-test` incl. `NativeSuite`), and the standalone ObjC host `lean/ffi/metal_host.m` (outside Lean's TCB) ([lean/README.md](../lean/README.md), [lean.md](lean.md)). |

Test references (in `tests/`, not in the package; nothing in `airlean` imports them):

| Path | Role |
|---|---|
| `tests/sem_ref/` | The Python AIR interpreter (`machine.py` scheduler, memory and race checks; `compile.py` instructions; `intrinsics.py`; `fp.py` bit-exact float arithmetic). The differential reference of the Lean finder ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)). |
| `tests/air_ref/` | The Python AIR parser, the reference Lean's parser is tested against (`tests/lean/test_lean_parse.py`). |
| `tests/symb_ref/`, `tests/*_ref.py`, `tests/*_reference.py` | References of stage C and of the other analyses Lean runs. |
| `tests/leandiff.py` | Differential cases between the interpreter and the Lean evaluator ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)). |

## Stage B semantics in brief

The Lean finder and the reference interpreter implement the same semantics.

- **Values:** integers are fixed-width; floats are bit-exact per format, including macOS 27 packed
  FP8 (`E4M3`/`E5M2`), FP4 (`E2M1`), and `UE8M0` MX scale types (`Sem/PackedFloat.lean`). With
  `air.compile.denorms_disable`, float32 subnormals are flushed to zero, as on the GPU.
  Results of fast-math division and of math functions that are not bit-exact on the GPU are
  approximate: `Sem/SpecUlp.lean` encloses single-precision transcendents in sound ULP intervals
  so definite ordered comparisons can still be decided while straddling branches stay SUSPECT,
  and the GPU's measured tables (`--math`, `--rcp`) give exact values where verified.
- **Memory:** each allocation keeps its bytes and a per-byte initialisation state. Pointers
  are (allocation, offset, address space). A device buffer is the **whole MTLBuffer**, not the
  range from the binding offset, because negative-stride views legally read before the
  binding. When the recorder knows a tensor's storage (`BufferBinding.extent`), the other bytes
  of the MTLBuffer read as stale data, reported as `oob-tensor` when they reach an observable
  use. MTLBuffers of 256 MiB or more are kept sparse, filled page by page.
- **Stored GPU pointers:** device addresses the host wrote into a buffer, a `setBytes` blob, or
  a depth-2/3 pointer target resource (argument buffers, PyTorch `pointerArgs`) are moved to the
  buffers they point into (`Dispatch.pointer_fixups`, `Dispatch.resources`). An address that
  cannot be resolved is a SUSPECT `unresolved-pointer`.
- **Taint:** bytes generated because no snapshot exists, values computed from them, and writes
  under a branch that depends on them are tainted; a finding that rests on a tainted value is
  SUSPECT. When a branch on a tainted value is taken, every location a write in the region it
  controls may write becomes tainted, and so does every location a write through a tainted
  address may reach: the exact bytes when the address is known, otherwise the allocation the
  pointer is based on, otherwise every writable allocation. The two fallbacks are named in the
  `taint_fallback` detail. Past 256 MiB of allocation-wide fallbacks every later DEFINITE of the
  launch becomes SUSPECT.
- **Multi-fill re-run:** a launch that read generated bytes and has a DEFINITE finding runs
  again with three other fills of those bytes (all-zero, all-one, the largest positive value of
  each element type), over the same threadgroups up to the last witness threadgroup. A DEFINITE
  stays DEFINITE only when every re-run shows it again as DEFINITE; the `multi_fill` detail
  gives each outcome. With a time limit the re-runs share what the first run left of it (at
  least half of it), so a launch costs at most 1.5 times the limit. `SemOptions(fills=())`
  turns it off.
- **poison and undef** are reported where they are observed (address, branch condition,
  divisor; a store of overflowed data only as SUSPECT), not where they are created, so legal
  hoisting of `nsw` arithmetic is not reported.
- **Schedule:** each thread runs to its next synchronisation point (barrier, `simdgroup_barrier`,
  SIMD-group collective, exit). Races are judged per barrier interval from per-thread access sets
  (including intra-threadgroup texture races in `Sem/Texture.lean`, which are DEFINITE when
  inputs are exact and witness-replayed by `airlean-check`); `Sem/RaceDetSound.lean` proves
  vector-clock soundness and the benign-race bridge to `Model/BenignRaces.lean`,
  `Sem/MemShadowOverlaySound.lean` proves sparse 4 KiB page overlay and parallel-TG access-set log
  soundness, and `Model/Epoch.lean` proves the memory race verdict holds for every schedule
  ([lean.md](lean.md)). Metal 4 command buffers, ML encoders (emitting both `ml_dispatch` and
  `opaque_pass` `kind: "ml"`), and unrecorded opaque encoders (Metal 4 / fallback `render`,
  `parallel_render`, `resource_state`, `io_texture`, `ml`) are recorded into the ordering trace and
  tracked by `Rec/Trace.lean` and `Hazard/HazardRules.lean`.
- **Atomics:** every atomic carries its memory order, scope and `mem_flags`; happens-before
  through release/acquire atomics, fences and barriers is tracked at a "guaranteed by Metal"
  level and a weaker level (SUSPECT), and `airlean-check` certifies fence and ordered-atomic races
  via `Check/SyncRace.lean` (`checkCutB`, all-`rf` sound).
- **Graphics & ray tracing:** `Sem/Render.lean` models `!air.vertex`/`!air.fragment`/`!air.mesh`/`!air.object`
  entry points with exact deterministic built-ins (`vertex_id`, `instance_id`, ...) and conservative
  `Lvl.apx` / `Val.poison` interpolated inputs; `Sem/Raytracing.lean` models standard ray-tracing
  intersection intrinsics conservatively as `Lvl.apx` (rejecting non-null custom intersection function
  tables and non-null user payload pointers).
- **Spin-waits:** a thread that keeps reading the same value at an atomic, coherent or volatile
  load yields; a threadgroup that cannot change what it polls is parked while the next
  threadgroups run. An earlier threadgroup waiting for a later one is a SUSPECT
  `occupancy-hang`.
- **Threadgroup sampling** (`sampling.tg_list`, options in `runopts.SemOptions`): grids of up to
  64 threadgroups run whole. Larger grids run the corners (partial edge groups), then up to 24
  shape groups in priority order (groups whose thread positions cross 2^31, 2^32, 2^16, 2^15, and
  2^24; penultimate and 2D/3D midpoint shape groups; and groups at power-of-two boundaries of the
  threadgroup grid), and 4 seeded random groups.
  After the base sample, further random groups run within a time budget of `tg_extra_factor` (0.5)
  times the base elapsed time (capped at `tg_extra_time = 5.0` s and at most 64 extra groups). A
  run takes at most `airlean.lean.stageb.MAX_THREADGROUPS` (4,096) threadgroups. Races between threadgroups
  are checked among those that ran.

## Not supported (reported as "not analysed")

Texture formats and kinds outside [apple-gpu.md](apple-gpu.md#8-textures) section 8; Metal 4
tensor-op forms other than the `matmul2d` and `convolution2d` models of
[apple-gpu.md](apple-gpu.md) section 7; Apple's own kernels without `--apple-air` (stage A
only, [findings.md](findings.md#apple-code)); GPU-driven indirect dispatch when the GPU-side
argument or ICB range snapshot is missing or unordered (commands a kernel encodes into an indirect
command buffer, a Metal 4 encoder's range held in a GPU-written buffer, or an indirect dispatch
whose arguments were not captured);
function-pointer calls other than through a recorded visible function table or linked `[[visible]]`
function; ray-tracing calls with non-null custom intersection function tables or non-null user
payload pointers; Metal 4 render encoders (`MTL4RenderCommandEncoder`); calls into dynamic
libraries the recording does not describe; pipelines built with linked functions the recorder
does not model. The fuzzer still covers these paths at the API level.

## Design decisions

| Decision | Why |
|---|---|
| **Record real launches instead of specifying kernels.** Only recorded launches are analysed | Many bugs live in the host's choice of launch, and the recorded launch is exactly the precondition a specification would have to assume. Running kernels with made-up launch sizes produced many false races ([BUGS.md](../BUGS.md) section C). Per-kernel specifications would be needed for tens of thousands of kernels before the first finding |
| **Analyse the AIR that shipped.** It is extracted from the shipped metallib; runtime-compiled kernels are compiled from the captured source with the captured options | Recompiling a library's sources does not guarantee the shipped bitcode |
| **GPU replay is a detection stage** (stage A), not only a validation aid | The validation layer reports out-of-bounds accesses observed on the GPU, and the chained replay recovers inputs that snapshots miss, which stage B then uses |
| **Poison and undef are reported where they are observed**, with taint for generated data and tiers | A strict semantics (an `nsw` violation or an `undef` use as an immediate error) rejects correct kernels: LLVM legally hoists `nsw` arithmetic and leaves `undef` in vector lanes |
| **Bit-exact float arithmetic in stage B; accuracy is the fuzzer's job** | Stage B needs concrete values to decide addresses and branches; accuracy is better checked against float64 at the API level |
| **Lean proves the race check sound once, for all kernels** | Stage B checks the measured access sets of one sequential run; proving exactly that check sound makes its verdict hold for every schedule |
| **Stage B runs on the Lean evaluator; the Python interpreter is a test reference only** | The finder's steps are then Lean's, as the deciders are. A launch the finder does not take is not analysed and is counted in the coverage block, never silent |
| **Lean is the only decider of CONFIRMED and DEFINITE**, with no Python form of the rules and no switch | A rule kept in two languages drifts. The rules that set a tier run in one place, next to their proofs |
| **An API-level differential fuzzer next to the sanitizer** | Numerical and algorithmic bugs and MPSGraph paths are invisible to a sanitizer |

## Background

What the Metal specification leaves open: the result of data races on ordinary memory,
out-of-bounds accesses, uninitialised reads and the initial contents of threadgroup memory,
termination and fairness, non-uniform barriers, the reduction order of `simd_sum`, rounding
mode and subnormal handling, the accuracy of tensor operations, and AIR itself (undocumented).
[apple-gpu.md](apple-gpu.md) records what Apple GPUs do in these cases.

Recurring bug patterns in MLX, PyTorch MPS and llama.cpp: 16- and 32-bit index overflow, partial
threadgroups and SIMD groups, and a host-chosen launch that breaks an implicit assumption of the
kernel. About half of the classes (memory, uninitialised, undefined behaviour, races) need no
functional specification, only the real launch, the real buffer sizes and a precise memory
model; numerical and algorithmic bugs need a reference, which the fuzzer provides.

## Trust base

| Name | Assumption | Support |
|---|---|---|
| A-PARSE | Lean's parser reads `.ll` faithfully | agrees with the reference parser (`tests/air_ref`) on the test kernels and the cached AIR, and prints back to `.ll` that parses to the same module (`tests/lean/test_lean_parse.py`) |
| A-AIR | `air.*` semantics match the hardware | GPU differential tests (`tests/sem/test_sem_gpu.py`, stage D), the MSL specification, the measurements of [apple-gpu.md](apple-gpu.md) |
| A-MEM | race-free kernels run sequentially consistently | specification 6.10.1; no formal Metal memory model is published |
| A-FP | safe-mode float arithmetic is correctly rounded; math functions are within the specification's accuracy table | specification, GPU differential tests |
| A-SAME | the analysed AIR is the AIR that runs | extracted from the shipped metallib; captured source and options; the library manifest refuses a metallib changed since recording ([recording-format.md](recording-format.md)) |
| A-LEAN | the Lean kernel, Lean core and the axioms `propext`, `Classical.choice`, `Quot.sound` are sound | Lean's small kernel; `lean/AxiomAudit.lean` shows no other axiom ([lean.md](lean.md#axioms)) |
| A-LEANC | the Lean compiler and runtime run the executables as their definitions say | Lean's own tests; each executable's answers are compared with the interpreter's or with frozen expected answers ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator), `tests/lean/test_lean_*.py`) |
| A-MODEL | the Lean model of AIR matches the hardware | as A-AIR, plus the Lean evaluator against the interpreter ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)) |
| A-JSON | Python hands Lean the observations faithfully | Lean reads recordings, certificates and `.ll` files itself where it can (`lean/AIRLean/Rec/`, `lean/AIRLean/IR/`); the JSON encodings are pinned by `tests/lean/test_lean_*.py` |
| A-STALE | the executable that runs is built from the current Lean sources | `lake build --no-build` per multicall binary (`airlean-bin` / `airlean-test`); in the wheel, SHA-256 hashes of the shipped sources, `airlean-bin`, and `libleanshared.dylib` |
| A-BACK | Apple's AIR-to-machine-code translation preserves meaning | none: differential testing only (stage D, random kernels in [apple-gpu.md](apple-gpu.md) 4.11); where the GPU's result differs from the AIR's meaning, the evaluator models the measured behaviour ([apple-gpu.md](apple-gpu.md)) |

## Validation of the tool

- **Known-bug regression** (`airlean dev regress`; GPU-free subset `tests/targets/test_regression_known.py`,
  `tests/core/test_golden.py`): fixed upstream bugs are found on the buggy versions and disappear
  with the fixed kernels; negative controls stay clean.
- **False-positive regression** (`tests/sem/test_regression_fp.py`): every false positive met so far.
- **GPU differential tests** (`tests/sem/test_sem_gpu.py`): interpreter results against the real
  GPU, bit-exact for integer and arithmetic results.
- **Random kernels** (`tests/airsmith.py`): UB-free generated kernels must give no finding and
  the GPU's result; planted defects with clean twins measure each stage ([developer.md](developer.md#tests)).
- **Tier guards** ([findings.md](findings.md#tier-guards-airleanenginefindingspy)): every CONFIRMED
  or DEFINITE finding must carry its producer's evidence.
- **Per-run canaries** (`airlean/gpu/canary.py`): with the GPU on, planted out-of-bounds and ordering
  kernels (each paired with a clean twin) must be reported accurately, or the run says its
  self-check failed.
- **User-level reproduction** (`airlean dev repro`): every bug shows a symptom through the public
  API in a fresh process.
- **Lean differential tests** ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator), `tests/lean/test_leandiff.py`,
  `tests/lean/test_lean_*.py`): the Lean evaluator, parser, integer, float and memory semantics
  against the interpreter, and each decider against frozen expected answers.
- **Lean re-check of the known findings** ([benchmark.md](benchmark.md#lean-re-check-of-the-known-findings)): the golden
  cases, the GPU gate and the known bugs re-run with Lean deciding.
- **Benchmark** ([benchmark.md](benchmark.md)): how many bugs of BUGS.md the tool detects on
  its own, and how many CONFIRMED/DEFINITE findings it reports on clean controls.

## Risks and open problems

- **Coverage is per recorded launch.** Other sizes are covered only by the fuzzer, by library
  test suites, or by symbolic sizes ([benchmark.md](benchmark.md#kernel-coverage)).
- **Unsupported constructs** are reported as not analysed (see above); Metal 4 `matmul2d` and
  `convolution2d` (plus slices and element pointers) have graduated out of `--preview`, while
  unmeasured layouts and other tensor-op forms remain `SUSPECT` or not analysed.
- **AIR versions** are undocumented and change between OS releases; the old
  `[[threadgroup(n)]]` encoding already caused one false positive.
- **A-MEM** cannot be discharged without a published Metal memory model.
- **Stage B speed** limits very large launches: threadgroup sampling trades completeness for
  time, and races between threadgroups are checked only among those that ran.
