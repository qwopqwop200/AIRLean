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
- [Lean-native engine, minimal Python boundary](#lean-native-engine-minimal-python-boundary)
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
   ([analyses.md](analyses.md)).
4. Show that it works by finding upstream-fixed bugs unaided on the versions before the fix,
   and showing that the finding disappears with the fixed kernel.

Non-goals: bit-exact texture filtering (`sample`/`gather`), Stage B concrete evaluation of custom
ray-tracing user payload pointers (while `Hazard/AccelOrder.lean` checks BLAS/TLAS/IFT/scratch
ordering), Metal 4 render-encoder replay, and tile shaders; verifying kernel generators
(MLX `mx.compile`, PyTorch Inductor) as such, rather than the kernels a program generates and
launches; proving Apple's AIR-to-machine-code compiler correct (differential testing checks
it: stage D, compiler triangulation, and the random kernels of [apple-gpu.md](apple-gpu.md) 4.11).

## Lean-native engine, minimal Python boundary

All CLI parsing, recording reading, AIR compilation/disassembly orchestration, Stage B/C
evaluation, Stage A/D Metal host coordination, inter-dispatch hazard analysis, Wave 1–9 checks,
report generation, caching, and verdict decisions live natively in compiled Lean 4
(`lean/AIRLean/` and `lean/Cmd/`). Python (`airlean/`, 24 `.py` files, ~3.3k lines, zero PyObjC or
numpy runtime dependencies) is restricted to the frozen `pip`/CLI launcher, `airlean.check()` /
`capture()` SDK, `pytest --airlean` plugin, `interpose.m` recorder launcher, and
`airlean/pyhook/` tensor-extent hooks.

`lean/lakefile.toml` builds two multicall Lean 4 binaries:

- **`airlean-bin`** (built by default and bundled stripped at ~31.3 MB in the macOS arm64 wheel)
  dispatches **22 compiled subcommands** (all 22 in `airlean.lean.EXES` / `PROD_SUBCMDS` in
  `airlean/lean.py` and exposed via POSIX shims): `cli` (full native CLI & pipeline),
  `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`, `symbcheck`, `fuzzcheck`,
  `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`, `proveCheck`, `metallibparse`,
  **`wavecheck`** (57 compiled persistent JSON-RPC ops covering Waves 1–9 at ~0.1 ms warm latency
  with zero `lake env lean --stdin` in production), the 6 Core Engine subcommands (`reportcmd`,
  `enginecmd`, `reccmd`, `hazardextcmd`, `explainperfcmd`, `utilcmd`, hosting 61 ops), and
  **`nativecli`** (`lint-report`, `verify-receipt`, `diff`, `metal-info`, `metallib-audit`,
  `wavecheck`). Eight subcommands write verdict seal records to `AIRLEAN_SEAL_LOG`.
- **`airlean-test`** dispatches **13** auxiliary test/diagnostic subcommands (`accesscheck` ..
  `native-suite`), including **`native-suite`** (**37** compiled native Lean test suites in
  `lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`, built as a separate
  `CmdTest` library with `-O0`, running in ~0.2 s CPU).

Runtime `*Defs` / `*Core` / `*Keys` modules decouple heavy proof modules from `airlean-bin`'s
transitive closure (keeping `FloatProof*`, `TaintNIFull`, `CmdOrderFastComplete`, `RelSim`, and
`LoopSummary` proofs out of the binary build) and split heavy proof modules (`ExecSemExt`,
`SimdSem`, `MemShadowSound`) for multi-core `lake build`. All OS/Metal FFI for the native GPU host
lives strictly outside Lean's TCB in the standalone Objective-C executable `lean/ffi/metal_host.m`
(`--info`, `--run`, and zero-Python `--record <out-dir> -- <cmd...>`), called only over
`IO.Process` JSON.

Every CONFIRMED or DEFINITE finding is decided by one of the `airlean-bin` Lean 4 subcommands
(`coveragecheck` counts coverage; `proveCheck` decides `airlean prove`; `wavecheck` decides Wave
1–9 audits, gates, and hardware litmus verdicts). There is no Python form of those rules and no
switch: a finding no executable decides is SUSPECT, and a missing or stale executable stops the
run with exit 4 ([usage.md#exit-codes](usage.md#exit-codes)). Every pipeline run and standalone
Lean command (`lean/Cmd/NativeCli.lean`, `NativeChecks.lean`, `VerdictCheck.lean`, `AirCheck.lean`,
`HazardCheck.lean`, `ApiCheck.lean`, `NanCheck.lean`, `FuzzCheck.lean`, `OverflowCheck.lean`,
`ProveCheck.lean`, `WaveCheck.lean`) verifies verdict seal records (`AIRLEAN_SEAL_LOG`,
`Verdict/Seal.lean`) so forged or unsealed CONFIRMED/DEFINITE findings are rejected before
returning. Stage B's search itself also runs in Lean (`leaneval`). The deciders, what each rests
on and what is proved are in [lean.md](lean.md#what-lean-decides); the table of executables is in
[lean/README.md](../lean/README.md).

## Data flow of a run

`airlean check PROGRAM` records, then analyses; `airlean analyze REC` analyses a recording. Both
invoke `airlean-bin cli` (`lean/AIRLean/Native/CliArgs.lean` -> `lean/AIRLean/Native/Pipeline.lean`
and `lean/Cmd/NativeChecks.lean`), with `airlean/analyze.py` forwarding Python API calls to the
same native pipeline.

```
 program (MLX, PyTorch, C++, Swift, ...)
      |  DYLD_INSERT_LIBRARIES
      v
 recorder: airlean/interpose.m (built and injected by airlean/recorder.py or metal_host.m)
      |  <rec>.jsonl          one line per dispatch: kernel, code origin, grid, bindings,
      |                       snapshots, setBytes, function constants
      |  <rec>.meta.jsonl     process start and end, library manifest, notes, tensor extents,
      |                       ML dispatches and execution failures
      |  <rec>.events.jsonl   ordering trace: command buffers, encoders, barriers, fences,
      |                       events, blits, commits, completions, host waits, releases
      |  <rec>.gpu.jsonl      GPU-side buffer snapshots (copied before dispatch),
      |                       indirect argument copies, and ICB range snapshots
      |  <rec>.blobs          content-addressed binary blob-store file (format 2 codecs:
      |                       0 raw, 1 zlib, 2 shuffle4+zlib, 3 lz4, 4 shuffle2+zlib [FP16/BF16,
      |                       default level 6], 5 uniform-fill [1-byte constant chunks]; configured
      |                       via MTLREC_BLOB_FILE / MTLREC_BLOB_CODEC; see recording-format.md)
      |  <rec>.after.jsonl    optional post-execution output buffers (when enabled)
      |  libs/                captured runtime MSL sources, options and copied metallibs
      v
 lean/AIRLean/Native/RecReader.lean & lean/AIRLean/Rec/ -> Dispatch / Recording model
      |
      v
 lean/AIRLean/Native/Pipeline.lean & lean/Cmd/NativeChecks.lean, per selected launch:
      +--> stage A: Metal GPU replay (AIRLean/Native/MetalHost.lean -> lean/ffi/metal_host.m)
      |      - out-of-bounds accesses, stack overflows, and tensor-alignment faults through Metal's
      |        shader validation layer
      |      - offscreen render replay for vertex/fragment/mesh/object draws
      |      - hardware MTLAccelerationStructure reconstruction (motion accel stays inexact/SUSPECT)
      |      - outputs of earlier dispatches of a command buffer chained into later inputs,
      |        through the blit copies and fills of the events file (and GPU-written ICBs)
      |      - repeated runs with identical inputs expose nondeterminism
      |      - Apple code: sentinel guards after its buffers (SUSPECT only)
      |      - the reconstructed inputs are handed to stage B
      +--> stage B: Lean 4 AIR evaluator (AIRLean/Native/MetalToolchain.lean + leaneval / monitorcheck)
      |      - AIR extracted from the shipped metallib or compiled from captured source;
      |        never recompiled from library sources
      |      - launch checks and static float-CAS lint (Verdict/Lint.lean)
      |      - leaneval parses the kernel's .ll, sets up memory, runs sampled threadgroups with
      |        the taint monitor, and runs multi-fill re-runs when generated bytes are read
      |      - monitorcheck certifies DEFINITE findings; unsupported launches count as "not analysed"
      +--> optional stage C (--symbolic): leaneval --symb checks all threads of a launch stage B
      |      did not run whole, verifying CaDiCaL LRAT proofs in-process (Symb/TabSound.lean,
      |      Symb/SymEvalProof.lean)
      |
      +--> benign race dismissal (Model/BenignRaces.lean), optional --triage, neighbour-fill
      |      confirmation (preview), and witness replay via airlean-check (Check/Replay.lean,
      |      Check/SyncRace.lean; unconfirmed findings demote to SUSPECT)
      +--> Apple cap, tier guards (Verdict/Guards.lean), DEFINITE OOB controllability labels,
      |      and coverage counting via coveragecheck (Verdict/Coverage.lean)
      v
 inter-dispatch & Metal API checks (hazardcheck, hazardextcmd, apicheck on .events.jsonl):
      dispatch races, host races, launch limits, GPU errors, unwritten reads, use-after-free,
      concurrent use, residency, and API validation
      v
 caps, gates & late stages (cap_apple, hwGate / HwProfiles.lean, preview gate):
      +--> stage D (default 4-launch / 15 s sample or --diffexec): GPU output via metal_host.m
      |      vs leaneval reference run
      +--> optional --precision (leaneval --precision + nancheck)
      +--> optional --live-validation, build failures, kernel identity, and op checks
      v
 verdictcheck (tier guards, seal verification via Verdict/Seal.lean, owner/known-bug labels)
 and reportcmd (text, JSON, SARIF, JUnit, Markdown, HTML, GitHub, Xcode, suppression files)
```

Outside `check` and `analyze`, Lean also decides `airlean nan-origin` and `analyze --precision`
(`nancheck`), `airlean-bin fuzzcheck` (and the fuzz gate of `verdictcheck`),
`airlean-bin overflowcheck`, `airlean prove` (`proveCheck`), and `airlean metallib-audit`,
`hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`,
`verify-opt` extensions, `kernel --abi-schema`, and `--target-profile` (`wavecheck`).

## Module map

Thin Python SDK & recorder boundary (`airlean/`, 24 `.py` files, ~3.3k lines, zero PyObjC/numpy
runtime dependencies):

| Path | Role |
|---|---|
| `airlean/interpose.m` | Objective-C dylib. Swizzles the methods of the concrete device, library, compute/render/mesh pipeline, encoder (compute, render, acceleration-structure, blit, Metal 4 ML) and command buffer classes. Records runtime-compiled sources, metallib paths, function constants, bindings and snapshots (with `.blobs` format 2 codecs `0`–`5`), acceleration-structure builds, dispatch/draw sizes, and the ordering trace ([architecture.md](architecture.md#events-lines)). Marks a snapshot invalid when an earlier dispatch of an incomplete command buffer may have written the buffer, or while waiting on an unsignalled event. Follows indirect command buffers (CPU-encoded and GPU-written `icb_exec`). |
| `airlean/recorder.py` | Builds the recorder dylib (`out/cache/record/`), injects it, and runs recorded programs. |
| `airlean/pyhook/` | `sitecustomize.py` (with `_airlean_site.py`) for recorded Python processes: reports PyTorch MPS tensor extents (`_airlean_torch_extents.py`) and MLX `mx.fast.metal_kernel` extents, inline sources, and `mx.eval`/`array.item` attribution (`_airlean_mlx_kernels.py`). Self-contained; never imports `airlean`. |
| `airlean/__main__.py`, `airlean/__main__.py`, `airlean/__init__.py` | Frozen `pip`/CLI entrypoint launching `airlean-bin cli` and re-exporting the public Python API. |
| `airlean/analyze.py`, `airlean/api.py`, `airlean/client.py`, `airlean/analyze.py`, `airlean/errors.py`, `airlean/lean.py`, `airlean/pytest_plugin.py` | Frozen public Python SDK (`check`, `capture`, `run_pipeline`, `load_jsonl`, `Dispatch`/`Finding`, exit codes, `airlean.client` recorder hooks, Lean binary locator & `out/` path resolution, and `pytest --airlean` plugin; [usage.md](usage.md)). |
| `airlean/lean.py` | Locates `airlean-bin` (22 subcommands in `PROD_SUBCMDS` = `EXES`) and `airlean-test` (`TEST_SUBCMDS`), verifies SHA-256 source/binary freshness stamps, creates POSIX shims, locates `cadical`, and strips `DYLD_*`/`MTLREC_*` with a 120 s timeout for JSON helper calls. |
| `airlean/profiles/*.json`, `docs/examples/` | 8 declarative Apple Silicon hardware profiles (synced into `Verdict/HwProfiles.lean` and `docs/compat.md` by `scripts/sync_hw_profiles.py`) and minimal runnable examples (`docs/examples/demo.py`, `docs/examples/add.metal`, `docs/examples/add.spec`). |

Native Lean 4 engine and standalone Metal host (`lean/`, `483` `.lean` files total, `442` under
`lean/AIRLean/`):

| Path | Role |
|---|---|
| `lean/AIRLean/Native/` | Full native CLI & pipeline: `CliArgs.lean` (46 registered commands), `RecReader.lean`, `MetalHost.lean`, `MetalToolchain.lean`, and `Pipeline.lean`. |
| `lean/AIRLean/IR/` | Canonical AIR lexer/parser (with Naga/Tint empty `asm sideeffect "", ""()` support), binary `.metallib` & bitcode lifter (`Metallib.lean`, `Bitcode.lean`, `BitcodeLift.lean`), devirtualization (`Devirt.lean`), backward slicing (`Reduce.lean`), WTO (`WTO.lean`), and CPU IR normalization (`CpuIrNorm.lean`). |
| `lean/AIRLean/Sem/`, `lean/AIRLean/Check/`, `lean/AIRLean/Model/`, `lean/AIRLean/Taint/` | Stage B AIR semantics (`EvalDriver`, `Finder`, `Float`, `PackedFloat`, `SpecUlp`, `Tensor`, `Texture`, `Render`, `Raytracing`, `MeshState`, `QuadUniform`, `TexelRace`), witness replay (`Check/Replay.lean`, `Check/SyncRace.lean`), concurrency/benign-race/litmus models (`Epoch`, `Barriers`, `Atomics`, `BenignRaces`, `Litmus`), and taint/constant-time proofs (`TaintNIFull`, `ConstTimeCheck`). |
| `lean/AIRLean/Verdict/`, `lean/AIRLean/Hazard/`, `lean/AIRLean/Api/` | Tier guards, preview gate, known-bug table, rule IDs, hardware profiles (`HwProfiles.lean`, `PortabilityCheck.lean`), verdict sealing (`Seal.lean`), coverage (`Coverage.lean`), inter-dispatch command ordering (`CmdOrder`, `HazardRules`, `Mtl4Order`, `AccelOrder`, `RenderFeedback`), and Metal API/bindless/IOSurface checks (`ApiRules`, `ArgBufCheck`, `IosurfaceCheck`). |
| `lean/AIRLean/Symb/`, `lean/AIRLean/Overflow/`, `lean/AIRLean/Prove/`, `lean/AIRLean/Nan/`, `lean/AIRLean/Fuzz/`, `lean/AIRLean/Rec/` | Stage C symbolic all-threads & size mode (`Symb/`), static 32-bit overflow audit (`Overflow/`), specification & equivalence proving (`Prove/`), NaN-origin & shadow-precision deciders (`Nan/`), fuzzer bounds & gates (`Fuzz/`), and fail-closed recording/certificate readers (`Rec/`). |
| `lean/Cmd/`, `lean/AirleanBin.lean`, `lean/AirleanTest.lean` | Multicall entrypoints `airlean-bin` (22 subcommands: `cli`, `nativecli`, `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`, `proveCheck`, `metallibparse`, `wavecheck`, and 6 Core Engine subcommands `reportcmd`/`enginecmd`/`reccmd`/`hazardextcmd`/`explainperfcmd`/`utilcmd`) and `airlean-test` (13 subcommands). |
| `lean/CmdTest/` | `NativeSuite.lean` and `NativeSuiteWaves.lean`: 37 compiled native Lean test suites built as a separate `CmdTest` library (`moreLeancArgs = ["-O0"]`) and dispatched via `airlean-test native-suite`. |
| `lean/ffi/metal_host.m` | Standalone Objective-C Metal host (`airlean-metal-host`, built via `scripts/build_native_host.sh`), strictly outside Lean's TCB; executes GPU queries, Stage A/D Metal replay, and zero-Python `--record` over `IO.Process` JSON. |

Tests and verification scripts (`tests/`, `scripts/`):

| Path | Role |
|---|---|
| `tests/` | 8 root pytest files (~587 lines, 28 fast tests): `conftest.py`, `test_native_suite.py` (invokes all 37 `airlean-test native-suite` suites), `test_contracts.py` (frozen `tests/api-v1.json` & CLI/API contracts), `test_native_cli_e2e.py`, `test_regression_bugs.py`, `test_recorder_and_api.py`, `test_metal_host.py`, and `test_docs_and_hygiene.py`, plus `contracts/`, `data/`, `fixtures/`, `golden/`, `kernels/`. |
| `scripts/` | 12 CI/release/verification scripts: `preflight.sh`, `build_native_host.sh`, `build_wheel.py`, `check_skips.py`, `generate_sbom.py`, `lean_forbidden.py`, `lean_mutants.py`, `lean_interp_crosscheck.py`, `arch_lint.py`, `prepublish_audit.py`, `sync_hw_profiles.py`, `sanitize_recorder.sh`. |

## Stage B semantics in brief

The Lean finder (`lean/AIRLean/Sem/`, `leaneval`) and witness replay (`lean/AIRLean/Check/`, `airlean-check`) implement the same AIR semantics.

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
  least half of it), so a launch costs at most 1.5 times the limit. Multi-fill re-runs are
  configured in `lean/AIRLean/Native/Pipeline.lean` and `lean/AIRLean/Sem/`.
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
- **Threadgroup sampling** (`lean/AIRLean/Native/Pipeline.lean` and `lean/AIRLean/Sem/`): grids of up to
  64 threadgroups run whole. Larger grids run the corners (partial edge groups), then up to 24
  shape groups in priority order (groups whose thread positions cross 2^31, 2^32, 2^16, 2^15, and
  2^24; penultimate and 2D/3D midpoint shape groups; and groups at power-of-two boundaries of the
  threadgroup grid), and 4 seeded random groups.
  After the base sample, further random groups run within a time budget of `0.5` times the base
  elapsed time (capped at `5.0` s and at most 64 extra groups). A run takes at most `4,096`
  threadgroups. Races between threadgroups are checked among those that ran.

## Not supported (reported as "not analysed")

Texture formats and kinds outside [apple-gpu.md](apple-gpu.md#8-textures) section 8; Metal 4
tensor-op forms other than the `matmul2d` and `convolution2d` models of
[apple-gpu.md](apple-gpu.md) section 7; Apple's own kernels without `--apple-air` (stage A
only, [analyses.md](analyses.md#apple-code)); GPU-driven indirect dispatch when the GPU-side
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
| **Stage B runs natively on the Lean evaluator (`leaneval`)** | Both the finder's steps and the verdict deciders live in Lean 4. A launch the finder does not take is not analysed and is counted in the coverage block, never silent |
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
| A-PARSE | Lean's parser reads `.ll` faithfully | tested by `airlean-test native-suite` (`lean/CmdTest/NativeSuite.lean`) and `airlean-test airparse`, with round-trip canonical print/parse proofs in `IR/ParseProof.lean` |
| A-AIR | `air.*` semantics match the hardware | GPU differential tests (`tests/test_cli_and_host.py`, stage D), the MSL specification, and the measurements of [apple-gpu.md](apple-gpu.md) |
| A-MEM | race-free kernels run sequentially consistently | specification 6.10.1; no formal Metal memory model is published |
| A-FP | safe-mode float arithmetic is correctly rounded; math functions are within the specification's accuracy table | specification, GPU differential tests |
| A-SAME | the analysed AIR is the AIR that runs | extracted from the shipped metallib; captured source and options; the library manifest refuses a metallib changed since recording ([architecture.md](architecture.md)) |
| A-LEAN | the Lean kernel, Lean core and the axioms `propext`, `Classical.choice`, `Quot.sound` are sound | Lean's small kernel; `lean/AxiomAudit.lean` (`2,082` theorems, `105,405` constants) and `lean/StatementsAudit.lean` (`77` headline theorems) show no other axiom ([lean.md](lean.md#axioms)) |
| A-LEANC | the Lean compiler and runtime run the executables as their definitions say | Lean's own tests; `scripts/lean_interp_crosscheck.py` and the 37 suites of `airlean-test native-suite` compare executable answers against frozen expectations and proofs |
| A-MODEL | the Lean model of AIR matches the hardware | as A-AIR, plus `scripts/lean_interp_crosscheck.py` and `airlean-test native-suite` |
| A-JSON | inputs and observations passed between `metal_host.m` and Lean match faithfully | Lean reads recordings, certificates and `.ll` files itself (`lean/AIRLean/Rec/`, `lean/AIRLean/IR/`, `lean/AIRLean/Native/RecReader.lean`); JSON contracts are pinned by `tests/test_lean.py` and `airlean-test native-suite` |
| A-STALE | the executable that runs is built from the current Lean sources | SHA-256 source/binary freshness stamps checked by `airlean/lean.py` for `airlean-bin` / `airlean-test` (and `libleanshared.dylib` in wheels) |
| A-BACK | Apple's AIR-to-machine-code translation preserves meaning | none: differential testing only (stage D, random kernels in [apple-gpu.md](apple-gpu.md) 4.11); where the GPU's result differs from the AIR's meaning, the evaluator models the measured behaviour ([apple-gpu.md](apple-gpu.md)) |

## Validation of the tool

- **Compiled native Lean test suites** (`lake exe airlean-test native-suite`, invoked by
  `tests/test_lean.py`): 37 compiled suites in `lean/CmdTest/NativeSuite.lean` and
  `lean/CmdTest/NativeSuiteWaves.lean` covering parser, IR, Stage B/C evaluator, taint, witness
  replay, hazards, Metal API rules, verdicts, Wave 1–9 checkers, and native CLI.
- **Known-bug & false-positive regression** (`tests/test_lean.py`,
  `tests/test_cli_and_host.py`): fixed upstream bug fixtures are found on buggy kernels and
  disappear on fixed twins; negative controls and false-positive regressions stay clean.
- **Frozen contracts & hygiene** (`tests/test_lean.py`, `tests/test_lean.py`,
  `tests/test_sdk.py`): pins `tests/api-v1.json`, exit codes, hardware
  profile sync, `arch_lint.py`, `prepublish_audit.py`, and recorder/Python API contracts.
- **GPU & Metal host checks** (`tests/test_cli_and_host.py`, `airlean doctor --probes`,
  `airlean selftest`): verifies `lean/ffi/metal_host.m`, per-run GPU validation & ordering
  canaries (planted OOB and race kernels paired with clean twins), and Stage A/D hardware behavior.
- **Tier guards & verdict seals** ([analyses.md](analyses.md#tier-guards)): every CONFIRMED or
  DEFINITE finding must carry its producer's evidence and a verified `AIRLEAN_SEAL_LOG` seal.
- **Lean cross-checks & proof audits** (`scripts/lean_interp_crosscheck.py`,
  `scripts/lean_forbidden.py`, `scripts/lean_mutants.py`, `lean/AxiomAudit.lean`,
  `lean/StatementsAudit.lean`): checks executable semantics against proofs, enforces zero
  forbidden primitives and zero `partial def`s under `lean/AIRLean/`, and validates proof
  resilience under mutation.
- **Benchmark** ([apple-gpu.md](apple-gpu.md)): historical re-detection, held-out, and
  planted-defect measurements of how many bugs of `BUGS.md` the tool detects and how many
  CONFIRMED/DEFINITE findings appear on clean controls (`0`).

## Risks and open problems

- **Coverage is per recorded launch.** Other sizes are covered only by the fuzzer, by library
  test suites, or by symbolic sizes ([apple-gpu.md](apple-gpu.md#kernel-coverage)).
- **Unsupported constructs** are reported as not analysed (see above); Metal 4 `matmul2d` and
  `convolution2d` (plus slices and element pointers) have graduated out of `--preview`, while
  unmeasured layouts and other tensor-op forms remain `SUSPECT` or not analysed.
- **AIR versions** are undocumented and change between OS releases; the old
  `[[threadgroup(n)]]` encoding already caused one false positive.
- **A-MEM** cannot be discharged without a published Metal memory model.
- **Stage B speed** limits very large launches: threadgroup sampling trades completeness for
  time, and races between threadgroups are checked only among those that ran.

---

## Recording format

A recording is what `airlean record` and `airlean check` write: the Metal compute, graphics
render, ray-tracing, and Metal 4 launches of a program, the bytes they read, and enough of the
host's Metal calls to order them. The writer is
the recorder (`airlean/interpose.m`); the sole native reader lives in compiled Lean 4
(`lean/AIRLean/Native/RecReader.lean` and `lean/AIRLean/Rec/`, exposed via `airlean-bin reccmd` /
`nativecli`; ordering traces are checked by `lean/AIRLean/Hazard/` via `airlean-bin hazardcheck`
and `hazardextcmd`; see [lean.md](lean.md)). This page is the specification of format 2.5;
older versions are in [Versions](#versions). The machine-readable JSON Schema for format 2.x
lines is [schema/recording-v2.json](schema/recording-v2.json) (validates JSONL line shapes; binary
`REC.blobs` layout such as format 2.5 `aligned-chunks` and full field semantics, including
reserved `guard_efault`, are documented below).

- [Files](#files) and [Process images](#process-images)
- Line types: [Dispatch lines](#dispatch-lines), [Meta lines](#meta-lines), [Events lines](#events-lines), [GPU lines](#gpu-lines), [Blob store](#blob-store), [After lines](#after-lines)
- [Versions](#versions), [Reader policy](#reader-policy), and [Validation](#validation)

### Files

For a recording `REC` (for example `out/recordings/check/20261213-010000.jsonl`):

| File | Written | Holds |
|---|---|---|
| `REC` | always | one [dispatch line](#dispatch-lines) per recorded launch |
| `REC.meta.jsonl` | always | [meta lines](#meta-lines): process start and end, notes, library manifest, snapshot invalidations, marks, tensor extents |
| `REC.events.jsonl` | unless `MTLREC_EVENTS=0` | the [ordering trace](#events-lines): one line per host call that orders GPU work |
| `REC.after.jsonl` | with `MTLREC_AFTER=1` (`record(..., after=True)`) | [buffer contents](#after-lines) when each command buffer completed |
| `REC.gpu.jsonl` | with snapshots, unless `MTLREC_GPU_SNAPSHOT=0` | [GPU-side snapshots](#gpu-lines): bytes copied on the GPU right before a dispatch, for bindings whose bytes were not final when it was encoded |
| `REC.blobs` | with snapshots or `MTLREC_AFTER=1` | the [blob store](#blob-store): snapshot bytes and long sources, each distinct piece stored once, compressed |
| `libs/` (next to `REC`, or `MTLREC_LIBDIR`) | when the program loads a metallib from memory | the library bytes, named `<first 12 bytes of sha256, hex>.metallib`; shared by the recordings of one folder |

Every file but `REC.blobs` holds one JSON object per line, UTF-8, `\n`-terminated. Bytes in
lines are base64 strings. The recorder appends: several processes write one file under a file lock, a whole line at a
time. A line it cannot write (for example on a full disk) is cut off again and named by a
`write-failed` note.

Snapshots hold the program's data, so the recorder creates the files 0600 and `libs/` 0700,
and `airlean record` and `check` create the recording's folder 0700.

The bytes of each binding are in the blob store: its dispatch line names them (`blob`), or
for a binding the recorder copied on the GPU, its line in `REC.gpu.jsonl` does, and when
`MTLREC_AFTER=1` its line in `REC.after.jsonl` does too (`blob`, falling back to inline `data`
base64 only when no blob store is open). `setBytes` arguments stay base64 in their lines. The
native Lean reader (`lean/AIRLean/Native/RecReader.lean`, `lean/AIRLean/Rec/`) loads snapshot
bytes only when the analysis uses them (keeping at most 64 MiB loaded) and reads the dispatch
file as a stream; what it keeps in memory is the dispatches' lines without
their snapshots, the meta file's marks and an index of the GPU lines.

### Process images

A recording can hold several processes: the program, its workers, a fork child, and the
image an `exec` starts under the same pid. Every line of every file carries `pid` and `epoch`.
The epoch is `CLOCK_MONOTONIC_RAW` in ns when the recorder started in that image: new at every
`exec` and in a fork child. (`pid`, `epoch`) names one process image.

Counters are per image: `seq` numbers the dispatches and `n` the events from 0, without holes;
command buffer, encoder, queue, fence and event ids are per image too. A fork child has no
start line and continues its parent's counts (Metal does not work in a fork child, so it
records nothing until it execs). AIRLean keys every dispatch by (`pid`, `epoch`, `seq`).

#### Out-of-process GPU work (XPC and launchd helpers)

The recorder relies on `DYLD_INSERT_LIBRARIES` and tracks only the recorded process and children
it starts directly through `fork`, `exec`, or `posix_spawn` (noting SIP-protected or excluded
children via `unrecorded-child`). GPU compute work submitted on the program's behalf by an
out-of-process XPC service or `launchd`-managed helper daemon is not intercepted and leaves no
`unrecorded-child` note.

Metal's own `MTLCompilerService` XPC service compiles shaders on the CPU and does not submit
compute work (an `unrecorded-child` note with `why` `protected` or `hardened` whose executable is
`MTLCompilerService` under `/System/Library/` is allow-listed as `gpu-free`).
None of AIRLean's current targets (MLX, PyTorch MPS, llama.cpp/ggml) delegate Metal compute
dispatches to XPC or `launchd` helpers; if a future target does, its out-of-process launches will
not appear in the recording.

### Dispatch lines

One line per `dispatchThreads*` / `dispatchThreadgroups*` call, also for commands of
indirect command buffers. Core fields map to `Dispatch` attributes in `airlean/analyze.py`
(with `fmt` dropped on read), and additional fields live in `Dispatch.extra`:

| Field | Type | Meaning |
|---|---|---|
| `fmt` | int | major format version of the writer (dispatch files travel without their meta file); not kept by the reader |
| `kernel` | string | `MTLFunction` name |
| `library_kind` | `metallib` / `source` / `unknown` | how the code was obtained |
| `library_path` | string or null | metallib file (a path of the recording machine, or one under `libs/`) |
| `source` | string or null | Metal source compiled at run time; null when it is in the blob store |
| `source_blob` | blob id, optional | the source (UTF-8) when it is 1,024 UTF-16 code units or longer (1 KiB for ASCII) |
| `compile_options` | object | `MTLCompileOptions` of `source` (`languageVersion`, `mathMode`, ...); `libraries`: the [dynamic libraries](#dynamic-libraries) it links |
| `function_constants` | object | index (string) -> `{type, value, raw}`; `raw` is base64; non-finite float values are the strings `"inf"`, `"-inf"`, `"nan"` |
| `dispatch_kind` | `threads` / `threadgroups` / `indirect` / `icb_exec` / `render` | the API used; `indirect` is written for every indirect dispatch whose arguments were not final at encode time (the reader rewrites `dispatch_kind` when `indirect_args` resolves on the GPU; if there is no GPU copy or it is `unordered`, the grid is unknown and the launch is not analysed); `icb_exec` marks a GPU-written ICB replay candidate; `render` marks a recorded Metal 3 graphics draw (`primitives`, `indexed`, `mesh_threadgroups`, `mesh_threads`) |
| `grid` | 3 ints | threads per grid (`threads`) or threadgroups per grid (`threadgroups`) |
| `indirect_args` | `{buffer, offset[, len]}`, optional | an indirect dispatch whose arguments were not final at encode time: the 12 bytes there (`len` 24: a Metal 4 `dispatchThreadsWithIndirectBuffer:`, threads per grid then threads per threadgroup, format 2.3) were copied on the GPU right before it ([GPU lines](#gpu-lines)), and the reader takes the grid from that copy (`threadgroups`, or `threads` and `threads_per_threadgroup` for `len` 24; origin word `indirect(resolved-on-gpu)`) unless it is `unordered` |
| `icb_range_pending` | `{call, cmd}`, optional (format 2.3) | command `cmd` of an indirect command buffer run by `executeCommandsInBuffer:indirectBuffer:` call `call`, whose range the GPU wrote: a candidate, read only when the [range copy](#gpu-lines) of that call holds it (the readers drop the others; origin word `icb(gpu-range cmd=N call=K)`) |
| `threads_per_threadgroup` | 3 ints | as passed |
| `threadgroup_memory` | object | index (string) -> bytes set with `setThreadgroupMemoryLength:atIndex:` |
| `buffers` | list of [bindings](#bindings) | `setBuffer`-bound buffers |
| `bytes_args` | list of `{index, data[, attribute_stride]}` | `setBytes` arguments (optional `attribute_stride` when set via `setBytes:length:attributeStride:atIndex:`) |
| `resources` | list of bindings, `index` -1 | buffers reachable only through a GPU address stored in memory (`useResource`) |
| `pointer_fixups` | list | `{in: bytes / buffer / resource, index / buffer, offset, target, target_offset[, aliases]}`: an 8-byte GPU address inside `bytes_args[index]`, bound buffer `index`, or resource `buffer` (discovered via bounded depth-3 BFS over the interval-tree buffer registry) that points `target_offset` bytes into buffer `target`; optional `aliases` lists `{target, target_offset}` for additional live buffers overlapping the same GPU address (e.g. placement-heap or `makeAliasable` aliases) |
| `private_unscanned_buffers` | list of int, optional | binding indices of bound `MTLStorageModePrivate` buffers (>= 8 bytes) whose contents could not be CPU-scanned for embedded GPU pointers at encode time (omitted when empty) |
| `private_unscanned_resources` | list of string, optional | `buffer_id`s of `MTLStorageModePrivate` resources (>= 8 bytes) whose contents could not be CPU-scanned for embedded GPU pointers at encode time (omitted when empty) |
| `nil_buffers` | list of ints, optional | indices bound with `setBuffer:nil` (the kernel sees a null pointer there); an index in neither `buffers`, `bytes_args` nor this list was never bound |
| `origin` | string | `rec:pid=N`, then words: `mtl4` (a Metal 4 dispatch), `render(...)` (a Metal 3 render draw), `indirect(...)` (how the grid of an indirect dispatch was found), `icb(HOW cmd=N call=K)` (command `N` of an indirect command buffer, run by the process image's `K`-th `executeCommandsInBuffer` call; `HOW` is `range`, `indirect-range`, or `gpu-range`; `call` from format 2.2), `linked-functions` (linked functions with complete provenance), and a word ending in `(unsupported)` for each construct the recorder could not capture (`textures-bound`, `function-table`, `raytracing`, `linked-functions` when one cannot be rebuilt, `unknown-gpu-address` and `argument-table-resource` for an argument-table address or `MTLResourceID` no recorded buffer has, ...): unresolved `(unsupported)` words stop analysis (while Stage A/B still handle supported `textures-bound(unsupported)`, `raytracing(unsupported)`, and complete `function-table(unsupported)` launches) |
| `textures` | list, optional | the textures bound (`setTexture*`, an argument table): `{index, type, pixel_format, width, height, depth, mipmap_levels, array_length, storage, usage}`, plus optional fields such as `uid`, `tex_id`, `sample_count`, `sparse`, `swizzle` (4-int array), view fields, `heap`, `hazard`, IOSurface plane geometry (`iosurface_plane`, `plane_width`, `plane_height`, `plane_bytes_per_row` when backed by an `IOSurface` plane such as NV12/P010), and `buffer`, `buffer_uid`, `buffer_offset`, `buffer_length`, `bytes_per_row` for a texture made from a buffer (its writes make that buffer pending). The launch's origin has `textures-bound(unsupported)`: stage B analyses it ([apple-gpu.md](apple-gpu.md#8-textures)), every other stage skips it. Dedupe signatures compare only `index` and the 9 texture layout keys (`TEX_SIG_KEYS`: `type`, `pixel_format`, `width`, `height`, `depth`, `mipmap_levels`, `array_length`, `buffer_offset`, `bytes_per_row`; `sample_count`, `swizzle`, and view fields are recorded on the texture object but excluded from dedupe signatures) |
| `samplers` | list of ints, optional | the sampler indices bound (emitted as a list of ints by the recorder; schema and validator also accept `{index}` objects) |
| `seq` | int | dispatch counter of the image |
| `command_buffer` | int | command buffer id in the image |
| `pid`, `epoch` | int | the process image |
| `caller_image` | string, optional | the image under `/System/` (not Metal itself) that created the library or the pipeline: Apple code ([analyses.md](analyses.md#apple-code)) |
| `loader_image` | string, optional | the image outside `/System/` that called `newLibraryWithData:` for the library (PyTorch: `libtorch_cpu.dylib`); the owner label names the Python package that installed it |
| `linked_blob` | blob id, optional | JSON `{linked_functions, linked_groups}` of a pipeline built with `MTLLinkedFunctions`, stored once per pipeline; the reader puts both fields on the dispatch. A writer without a blob store writes the two fields on the line |
| `linked_functions` | list | the linked functions (`functions`, then `privateFunctions` with `private` true): `name`, `function` (the library function it specialises, when it was made under another name) and its library's `library_kind`, `library_path`, `source` / `source_blob`, `compile_options`, `function_constants`; for a stitched library `library_origin` `stitched` and `stitched`: `{functions: [entries], graphs: [{name, nodes: [{name, args: [{input} or {node}], deps}], n_nodes, output, attributes}]}` (the graph's own nodes first, then the output node); for a library MPS built with the private `newLibraryWithDAG:functions:error:`, `library_origin` `dag`, `dag` / `dag_blob` (the description) and `dag_functions` (entries) |
| `linked_groups` | object | `MTLLinkedFunctions.groups`: call-site label -> function names |
| `function_tables` | list, optional | the visible function tables bound to the encoder (`setVisibleFunctionTable*`): `{index, size, entries}`, `entries` the name of the linked function set at each entry (`setFunction:atIndex:`, `setFunctions:withRange:` with a handle from `functionHandleWithFunction:`) or null; written only when every bound table was made by the launch's pipeline from handles the recorder saw made, and none is reached through `useResource`. The origin keeps `function-table(unsupported)`; a 2.1 reader makes it `function-table` unless a `table-changed` line names the launch, and else drops the field |
| `preloaded_libraries` | list, optional | the pipeline's `preloadedLibraries`: [dynamic libraries](#dynamic-libraries) |
| `linked_libraries` | list, optional | the libraries of the linked functions: path, or the `/System/` image that created them |
| `binary_archives` | int, optional | binary archives in the pipeline's descriptor, emitted as an int count by the recorder (schema also accepts an array form; shader validation may not instrument a pipeline taken from one) |
| `pipeline_options` | object, optional | compute pipeline descriptor options: optional `maxTotalThreadsPerThreadgroup` (int, when > 0), `threadGroupSizeIsMultipleOfThreadExecutionWidth` (bool, when true), `supportIndirectCommandBuffers` (bool, when true), and `maxCallStackDepth` (int, when > 1); omitted when none is set |
| `pipeline_stats` | object, optional | official `MTLComputePipelineState` runtime metrics (`max_total_threads_per_threadgroup`, `thread_execution_width`, `static_threadgroup_memory_length`) consumed by `airlean perf` (`perf-occupancy`, `perf-simd-util`) |
| `acceleration_structures`, `rt_has_ift` | list / bool, optional | recorded ray-tracing `MTLAccelerationStructure` bindings and whether a non-null intersection function table was bound |
| `icb_exec`, `icb_fixups`, `pso_fixups`, `icb_pipelines`, `icb_resources` | objects / arrays, optional | GPU-written indirect command buffer execution metadata for Stage A chained replay: `icb_exec` and `icb_pipelines` are objects (`icb_pipelines` maps pipeline id -> spec), while `icb_fixups`, `pso_fixups`, and `icb_resources` are arrays (`icb_resources` items are `{icb, usage, descriptor}`) |
| `stage`, `render` | string / object, optional | `stage` is always emitted as `"render"` by the recorder, and `render` holds per-stage functions/buffers and render-pass/draw descriptor metadata for `dispatch_kind == "render"` draws (render draws emit dispatch lines without corresponding compute `dispatch` event lines) |
| `skipped` | `dedupe` / `budget`, optional | the snapshots of this launch were not taken: its launch signature was already snapshotted `MTLREC_DEDUPE_N` times, or the recording reached its byte budget (`MTLREC_MAX_BYTES`). Every binding then has `data` null |

#### Dynamic libraries

An `MTLDynamicLibrary` (in `compile_options.libraries` and `preloaded_libraries`) is
`{install_name}` plus where it came from: from `newDynamicLibrary:error:`, the fields of its
library as on a dispatch line (`library_kind`, `library_path`, `source` / `source_blob`,
`compile_options`, ...); from `newDynamicLibraryWithURL:error:`, `library_kind` `metallib`,
`library_path` the file and `library_origin` `newDynamicLibraryWithURL` (a serialized dynamic
library: a fat binary whose slices are a metallib and the GPU's code); else `unknown` true.

#### Bindings

| Field | Type | Meaning |
|---|---|---|
| `index` | int | `[[buffer(index)]]` (-1 for resources) |
| `length` | int | bytes visible to the kernel: `MTLBuffer.length - offset` |
| `offset` | int | `setBuffer` offset |
| `buffer_id` | string | address of the `MTLBuffer` object, hex; unique among live buffers of one image |
| `alloc_length` | int or null | `MTLBuffer.length` |
| `gpu_address` | int or null | `gpuAddress + offset` at record time |
| `heap_id`, `heap_offset`, `heap_size`, `heap_type` | int, int, int, `"placement"` / `"automatic"`, optional | present when the buffer was allocated from an `MTLHeap`; records the heap's recorder UID, the buffer's byte offset in the heap, the heap's byte size, and whether it is a placement or automatic heap |
| `blob` | `{id, start, len}`, optional | the snapshot: bytes `[start, start + len)` of the buffer at encode time, in the [blob store](#blob-store); `start` is 0 when the whole buffer fits the snapshot cap, else `offset` |
| `data` | null (base64 in format 1 and in lines AIRLean writes) | the visible bytes, `[offset, start + len)` of `blob` cut at `length`: shorter than `length` when the binding is larger than the snapshot cap (a window `[offset, offset + cap)`); none when not captured |
| `data_before` | null (base64 in format 1) | bytes `[0, offset)` of `blob`, when `start` is 0 |
| `data_valid` | bool | the recorder found `data` to be what the kernel reads (see [Snapshot validity](#snapshot-validity)) |
| `logical_length` | int or null | not written by the recorder (used only in hand-written test specs) |
| `snap` | `gpu`, optional | the recorder copied this binding on the GPU instead (see [GPU lines](#gpu-lines)): no `blob`, and `data_valid` false in the line; the reader takes the bytes from `REC.gpu.jsonl` |
| `resident` | string, resources only | `use` / `useResource` (`useResource` on the encoder), `bound` (bound at an index for an earlier dispatch of the encoder), `heap` (its heap given to `useHeap`), `set` (it or its heap committed in an active `MTLResidencySet`), `texture` (backing buffer of a bound buffer-backed texture), `indirect_range` (indirect range buffer), `alias` (overlaps the GPU address of a resident primary target), or `none`: how the buffer was made resident for the launch; absent in older recordings |
| `extent`, `extent_src` | `[start, end)` or null, string or null | bytes of the buffer that hold the PyTorch tensor bound here (`torch-input`: an aten op's read-only input, or any tensor passed to a `torch.mps.compile_shader` kernel; `annotation`: a range the program declared with `airlean.client.extent`, [usage.md](usage.md)); the reader adds `torch-output` extents from meta `extent` lines and `kernel-arg` extents from `airlean:args` marks |
| `attribute_stride` | int, optional | non-zero `attributeStride` passed to `setBuffer:offset:attributeStride:atIndex:` |

#### Snapshot validity

A snapshot is written valid only when it is what the kernel reads: no command buffer that has
not completed binds or writes the same memory (by address range, so aliasing buffers count), no
earlier command buffer of the queue is enqueued but not committed, no encoded event wait is
unsatisfied, no IO command buffer that loads into it is running, and no command buffer with an
unrecorded/opaque encoder (such as a render, acceleration-structure, or resource-state encoder
whose buffer writes the recorder does not track for snapshot invalidation) has not completed. At `commit` the recorder hashes the valid snapshots of shared buffers
again (and re-snapshots/re-hashes `MTLStorageModePrivate` buffers when `MTLREC_SNAPSHOT_PRIVATE` is
not `0`), and checks the command buffers that run first and were encoded since; a changed or
touched one gets a meta `invalid` line.

The reader then decides per binding:

- in an image whose start line requires `snapshot-validity`: as written, except the bindings
  of a buffer named by an `invalid` line for that `seq`, which are inexact;
- in an image whose start line does not require it (format 1.1 and older): all inexact (those
  recorders missed some stale cases);
- a dispatch line with `fmt` and no start line for its image (a dispatch file without its meta
  file): all inexact;
- a dispatch line without `fmt` and without a start line (format 0, or written back by
  AIRLean, for example test fixtures): as written.

A binding with `snap: gpu` in an image that requires `snapshot-validity`, and no `invalid`
line, takes the bytes of its [GPU line](#gpu-lines) instead and is exact (a window when the
copy ends before the binding); without a usable GPU line it stays inexact.

An inexact input keeps every finding that depends on it at SUSPECT.

### Meta lines

Each has `phase`, `pid` and `epoch`.

| `phase` | Fields | Written |
|---|---|---|
| `start` | `format` (`airlean-recording`), `format_version` (`"2.5"`), `requires` (`["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"]`), `classes`, `counts`, `unsupported`, `dispatches`, `command_buffers`, `commit_recheck` (optional bool), `blobs_path` (optional string, when `MTLREC_BLOB_FILE` is set), `env` (optional, see below) | first, when the recorder starts in an image |
| `exit` | `classes`, `counts` (calls per hooked selector), `unsupported` (API the recorder saw but does not record, e.g. Metal 4 render and machine-learning encoders), `dispatches` (the image's dispatch count), `command_buffers`; with `MTLREC_CENSUS=1`, `census` (below) | at `exit` and `_exit`, after waiting up to 2 s for the completion handlers of committed command buffers; on SIGTERM (when the program left its default action) only `unsupported` (empty), `dispatches`, `command_buffers` and `signal: "SIGTERM"`, and only when no recorded command buffer has work open, `unsupported` would be empty and the census is off: otherwise the image has no exit line |
| `crashed` | `signal` (`SIGABRT`, `SIGSEGV`, `SIGBUS` registered in `crash_sigs`; `crash_sig_name` also has labels for `SIGINT`, `SIGHUP`, `SIGNAL`), `dispatches`, `command_buffers`, `active_cbs` (uncompleted recorded command buffers) | async-signal-safe record written on a crash signal before re-raising with `SIG_DFL`; analysis trusts only completed command buffers of that image and marks the run untrusted (`coverage.crashed: true`) |
| `exec` | `path`, `dispatches` | before an `exec` replaces the image |
| `exec-failed` | | the `exec` returned: the image goes on, its `exit` line comes later |
| `note` | `what` plus variant-specific fields (listed below) | when it happens |
| `library` | `path`, `size`, `mtime_ns`, `sha256` | once per metallib file per image, when the program loads it by path |
| `invalid` | `seq`, `buffer` (a `buffer_id`, `*indirect*`, or `*icb*`), `why` | at `commit`, for a valid snapshot whose bytes changed since encoding (`why`: `changed before commit`), whose memory GPU work that runs first touched since encoding (`GPU work committed before`), or an ICB mutated between `executeCommandsInBuffer` and `commit` (`ICB mutated before commit`) |
| `cb-checked` | `cb` (command buffer id) | at `commit`, after `recheck_snapshots` finishes verifying all encode-time snapshots and ICB states of `cb`; when `start` carries `commit_recheck: true`, dispatches of a command buffer with no `cb-checked` line are marked inexact (uncommitted) |
| `table-changed` | `seq`, `table` (a buffer index) | an entry of a visible function table was set before a command buffer that launch `seq` was encoded in, with the table bound at `table`, completed: its `function_tables` are not what the GPU read |
| `mark` | `label`, `seq` (the next dispatch) | `mtlrec_mark(label)` called by the program; labels starting `airlean:` come from the Python hook (below) |
| `extent` | `buffer`, `nbytes`, `seq_lo`, `seq_hi` | a PyTorch op result occupied `[0, nbytes)` of the buffer for dispatches `[seq_lo, seq_hi)` |
| `build-failed` | `kind` (`library` / `function` / `pipeline`), `api`, `name` (optional), `library_path` (optional), `caller_image` (optional), `error` (optional `NSError` text), `domain` / `code` (optional), `seq` | a Metal library, function, or compute-pipeline creation call returned `nil` |
| `ml_dispatch` | `cb`, `enc`, `pipeline`, `label`, `arg_table`, `heap` | an `MTL4MachineLearningCommandEncoder` invoked `dispatchNetworkWithIntermediatesHeap:` |
| `program-exit` | `returncode`, `stderr_tail` | written after recording by `airlean.recorder.record` when the recorded process exited non-zero |

`note` variants (`what`):

- `write-failed`: `file` (`dispatches` / `events` / `after` / `gpu` / `blobs` / `meta`), plus the
  lost line's `seq` or `n`, or `bytes` and `error` for `blobs`, or `why: "guard trap ring overflow"`
  with `dropped` (count) when `file` is `events` under `MTLREC_GUARD=1`; `meta` notes lost meta
  lines and is written just before `exit` (omitted if this note fails too).
- `unrecorded-child`: `path` and `why` (`protected` for a SIP-protected binary that drops
  `DYLD_INSERT_LIBRARIES`, `hardened` for a hardened-runtime/restricted binary without
  `allow-dyld-environment-variables`, `environment` for a child started without the recorder in its
  environment, `excluded` for a child `MTLREC_CHILDREN` left out); a protected `PROGRAM -c CMD`
  also carries `cmd` (cut to fit) and `cmd_len` (length in bytes).
- `late-load`: the recorder was loaded after the program started.
- `api-validation`: `message` (a Metal API-validation message from the curated list, written after
  the run by `record(..., api_validation=True)`).
- `unwaited`: `command_buffers` (committed command buffers whose completion handlers had not run
  2 s after exit began; their GPU-side and after snapshots are missing).
- `late-residency`: `seqs` (launches with a `none` resource whose encoder later called
  `useResource` or `useHeap`).
- `rotated`: `path` (the next segment written by `mtlrec_rotate`).
- `rotate-failed`: `path` and `why` (`"rc=<code>"` when a `SIGUSR1`-triggered rotation failed).
- `guard-unprotect-failed`: `pages` and `errno` (`mprotect(orig_prot)` failed while restoring saved
  `orig_prot` on guarded buffer pages).

`env` says where the image ran: `executable` (the path it was started as), `python` (the
version, when the executable is a Python; absent otherwise), `macos` and `macos_build`
(`kern.osproductversion`, `kern.osversion`), `gpu` (the device name), `gpu_family` (the highest
Apple GPU family the device supports, `apple9`), `metal` (the Metal framework's version). An
unknown value is null. Library versions are not in it: the `library` lines name the files, and
the analysis maps them to packages. The reader does not need `env`; reports copy it.

`mtlrec_rotate` ([usage.md](usage.md)) ends a process image in one recording and starts a new one,
with a new epoch, in another (with its own side files and, unless a shared blob store is active,
blob store): one pid can have several images in a recording, each with its start and exit line.
When rotating away from the current recording, `mtlrec_rotate` writes a `rotated` meta note with
the next recording's `path` before the `exit` line (legacy `airlean:rotated ` marks are also
accepted by the reader); the coverage block lists these (not a gap: that work was analysed there).

A call of an `mx.fast.metal_kernel` kernel writes a mark before MLX runs anything, labelled
`airlean:args ` followed by JSON `{"name", "grid": [x, y, z], "args": {param: nbytes or null}}`
(`airlean/pyhook/_airlean_mlx_kernels.py`). The reader gives a launch of
`custom_kernel_NAME...` with that grid the extent `[offset, offset + nbytes)` of each parameter
(`kernel-arg`) only when every such call before it (MLX evaluates lazily) gives that parameter
the same size, the size fits the buffer, and the image recorded as many launches of
`custom_kernel_NAME...` as calls of NAME (a launch without a recorded call cannot borrow
another call's sizes). A call while `mx.compile` or `mx.export_function`
traces writes `"grid": null, "args": null`, a call of a function `mx.import_function` loaded
writes all three null, and a mark that cannot be read counts as one of these: no later launch
of that kernel (any kernel, without a name) gets extents.

Making a kernel with `mx.fast.metal_kernel` or `torch.mps.compile_shader` writes a mark
`airlean:kernel ` followed by JSON `{"source", "file"}` for source text up to 256 KiB
(`_MAX_SOURCE_BYTES = 1 << 18` characters) whose JSON-encoded mark fits within 512 KiB
(`_MAX_MARK_STR`), or `{"source_sha256", "source_prefix", "source_len", "truncated",
"file"}` when the source or serialized mark exceeds those caps, together with the Python file that made the kernel. The reader
sets `source_origin` on a dispatch whose source holds that text once when the file holds it once,
so findings name the line in that file.

After a Python call that encoded dispatches (an aten op, a `compile_shader` kernel call,
`mx.eval`, `mx.async_eval`, `array.item`, `array.tolist`) the hook writes a mark `airlean:at `
followed by JSON `{"lo", "hi", "at", "op" | "module" | "via"}`: dispatches `[lo, hi)` of the
image were launched from Python line `at` (`FILE:LINE`), by aten op `op` inside module
`module`, or evaluated by `via` (`airlean/pyhook/_airlean_site.py`). The reader gives a
dispatch inside exactly one such range that record as `extra["python"]` (findings:
`details.python`); ranges that overlap (two threads at once) give none.

Once per image, after `import torch`, the torch hook writes a mark `airlean:lib ` followed by
JSON `{"torch": VERSION, "mode": BOOL}`. The reader gives `VERSION` to the sites of aten ops
(`"lib": "torch VERSION"`, the owner of PyTorch's kernels); `mode` says whether PyTorch ran
under the hook's dispatch mode (false with `MTLREC_TORCH_MODE=0`), and the coverage block
notes the images where it did. A mark without `mode` is read as false. `airlean/pyhook/`
also emits `airlean:view ` (consumed by `lean/AIRLean/Rec/` to attach tensor view
descriptors), `airlean:kcall ` (consumed by `lean/AIRLean/Verdict/KernelIdentity.lean` for
kernel-identity checking), and `airlean:opdiff ` (consumed by `airlean-bin` for op-level numeric
cross-checking).

`census`: `{calls: [[class, selector, count]...], classes, complete}`. The
recorder wraps every instance method it does not hook, of the Metal classes it meets (those it
hooks and those of buffers) and their superclasses below NSObject, in a counting stub; `calls`
are the program's calls of them: not from inside a hook, not the recorder's own, and not from
Metal's own images (Metal, IOGPU, the AGX driver, MetalTools). `complete` is false when the
recorder's stub table (16,384) ran out. arm64 only.

### Events lines

Each has `ev`, `pid`, `epoch` and `n`, the image's event counter, assigned under the file lock,
so `n` is the order of the API calls. Buffers are `[buffer_id, uid]` pairs; the `uid`
distinguishes buffers that reuse an address.

| `ev` | Fields | API |
|---|---|---|
| `buffer` | `buf`, `uid`, `len`, `storage`, `heap`, `hazard` (`tracked` / `untracked`), buffer-only `hazard_raw` and `gpu_addr` (omitted for `tex: true` and `icb: true`), optional `heap_uid`, `heap_type`, `heap_offset`, `aliasable` (or `tex: true` / `icb: true` for textures/ICBs) | first time a buffer, texture, or ICB is bound |
| `cb` | `cb`, `q`, `unretained`, optional `mtl4` (format 2.4: `1` for an `MTL4CommandBuffer`, whose `q` is `0` until `commit`), optional `allocator` (Metal 4), optional `io` (`1` for `MTLIOCommandBuffer`) | a command buffer is created (or begun with `beginCommandBufferWithAllocator:`) |
| `enc` | `enc`, `cb`, `kind` (`compute` / `blit` / `ml`), `concurrent`, optional `mtl4` (format 2.4: `1` for an `MTL4ComputeCommandEncoder`) | an encoder is created |
| `dispatch` | `seq`, `enc`, `cb`, `bufs`, `pso` (`max_threads`, `exec_width`, `static_tg`); optional `icb_exec` (bool, GPU-written ICB); `icb_call` (format 2.2) for a command of an indirect command buffer: the number `K` of its `executeCommandsInBuffer` call, as in its origin; `icb_pending` `[i, i + 1]` (format 2.3) for a candidate command (`icb_range_pending`): dropped unless it ran | a dispatch (its dispatch line has the same `seq`). Commands of one call run concurrently, also in a serial encoder, unless a `setBarrier` (a `barrier` event) orders them (measured; see [apple-gpu.md](apple-gpu.md), section 6); without `icb_call` (older recordings) the hazard checker takes them as ordered in a serial encoder |
| `barrier` | `enc`, `scope` (`MTLBarrierScope` bits) or `resources`; `after`, `before`, `vis` (format 2.4: `MTLStages` and `MTL4VisibilityOptions` of `barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:`); `icb` (command index) for an indirect command; `icb_call` and `icb_pending` `[lo, hi)` (format 2.3) for a barrier of a call whose range the GPU wrote: a command with `setBarrier`, or a run of commands the recorder did not see (`unseen`); dropped when the copied range misses it | `memoryBarrier*`, `barrierAfterEncoderStages:...`, `setBarrier` of an indirect compute command |
| `q_barrier` | `enc`, `cb`, `kind` (`consumer` / `producer`), `after`, `before`, `vis` (format 2.4) | `barrierAfterQueueStages:beforeStages:visibilityOptions:` (`consumer`) and `barrierAfterStages:beforeQueueStages:visibilityOptions:` (`producer`) |
| `fence_update`, `fence_wait` | `enc`, `fence`, optional `stages` (format 2.4: `MTLStages`) | `updateFence:`, `waitForFence:`, `updateFence:afterEncoderStages:`, `waitForFence:beforeEncoderStages:` |
| `signal`, `wait` | `cb`, `event`, `value` | `encodeSignalEvent:value:`, `encodeWaitForEvent:value:` |
| `q_signal`, `q_wait` | `q`, `event`, `value` (format 2.4) | `MTL4CommandQueue` `signalEvent:value:`, `waitForEvent:value:` |
| `blit` | `enc`, `cb`, `op` (`copy` / `fill` / `icb_reset` / `icb_copy` / `icb_optimize`), `src`, `src_off`, `dst`, `dst_off`, `size`, `value`, optional `io` (`true` for `MTLIOCommandBuffer` loads) | `copyFromBuffer:...`, `fillBuffer:range:value:`, ICB blit ops, texture/tensor copies (`tex_ref`/`bref`), or `generateMipmapsForTexture:` (emits `op: "copy"` with `src == dst`, and `size: 1` for non-buffer-backed textures or remaining buffer length for buffer-backed textures) |
| `mtl4` | `q` | a Metal 4 command queue was created. In format 2.4 Metal 4 work writes ordering events (`cb`, `enc`, `commit`, `dispatch`, `blit`, `barrier`, `q_barrier`, `q_signal`, `q_wait`, `fence_update`, `fence_wait`, `complete`, `host_wait`); pure Metal 4 compute-dispatch pairs in measured relations (`concurrent-encoder`, `cross-encoder-mtl4`, `cross-command-buffer`, `cross-queue`) without partial/`vis = 0` barriers can reach DEFINITE (see [apple-gpu.md](apple-gpu.md), section 6), while mixed Metal 3/4 pairs, Metal 4 blits/ICBs, `vis = 0` barriers, and Metal 3 cross-CB/queue pairs alongside a Metal 4 queue remain capped at SUSPECT |
| `end` | `enc` | `endEncoding` |
| `enqueue` | `cb` | an explicit `enqueue` |
| `commit` | `cb`, optional `q` (format 2.4: queue id for `MTL4CommandQueue` `commit:count:`) | `commit`, `commit:count:` |
| `complete` | `cb`, `status`; on error `domain`, `code`, `error`, and optional `encoder_info` (`[{label, state[, signposts]}]`, emitted whenever Metal supplies `MTLCommandBufferEncoderInfoErrorKey`, enabled by `MTLREC_GPU_ERROR_STATUS=1`; `signposts` omitted when empty) | the recorder's completion handler |
| `wait_enter` | `cb`, `tid`, `kind` (`"completed"` / `"scheduled"`), `enqueued` (bool), `committed` (bool) | emitted immediately before blocking in `waitUntilCompleted` or `waitUntilScheduled` (used by `Api/HostLifecycle.lean` to detect uncommitted waits and wait-for cycles) |
| `present` | `cb`, `present_epoch` | `presentDrawable:` on a command buffer; increments the monotonic per-process presentation epoch counter (used by `Hazard/FrameRing.lean` for frame-ring reuse checks) |
| `host_wait` | `cb`, `status`, optional `via` | the program saw the command buffer finish (`waitUntilCompleted`, a final `status`, `addCompletedHandler:`, or Metal 4 `addFeedbackHandler:`) |
| `host_event` | `event`, `value`, optional `via` | the program saw a shared event's value (`signaledValue`, `waitUntilSignaledValue:timeoutMS:`, or `notifyListener:atValue:block:`) |
| `host_signal` | `event`, `value` | `setSignaledValue:` on a shared event |
| `argbuf_slot` | `argbuf_uid`, `slot`, `kind` (`"buffer"` / `"texture"` / `"sampler"` / `"accel_struct"`), `target_uid`, `offset` | `MTLArgumentEncoder` slot setters (`setBuffer:offset:atIndex:`, `setTexture:atIndex:`, `setSamplerState:atIndex:`, `setAccelerationStructure:atIndex:`, and range variants; consumed by `Api/ArgBufCheck.lean`) |
| `purgeable` | `uid` (buffer) or `heap_uid` (heap), `state`, `purgeable_prev` | `setPurgeableState:` on a buffer or heap, recording both the requested state and the previous `MTLPurgeableState` returned by Metal (detects evicted/empty reads in `Api/HostLifecycle.lean`) |
| `release` | `uid`, `how` (`free` / `empty` / `volatile`), `pending` (`[[cb, status, committed]]`) | a buffer was freed (its dealloc) or made purgeable (`setPurgeableState:`) while command buffers that use it had not completed; `status` is each one's status at that moment (-1: unknown). Not written when none is pending |
| `buffer_free` | `uid` | a buffer was freed (`dealloc`) with no pending command buffers using it (used for heap-offset reuse ordering) |
| `aliasable` | `uid`, optional `heap_uid` | `makeAliasable` was called on a heap-allocated resource |
| `allocator_reset` | `uid`, `pending` (`[[cb, status, committed]]`) | `MTL4CommandAllocator` `reset` was called while command buffers backed by it were still in flight |
| `indirect_read` | `enc`, `cb`, `op` (`indirect_args` / `icb_range` / `icb_exec`), `src` (`[id, uid]`), `src_off`, `size` | an indirect compute dispatch or `executeCommandsInBuffer:` read an indirect argument or ICB range buffer |
| `sparse_map` | `q`, `kind` (`buffer` / `buffer_copy` / `texture` / `texture_copy`), `buf` or `tex` (or `src`, `dst`), optional `heap_uid`, `count` | `MTLCommandQueue` / `MTL4CommandQueue` sparse tile mapping update or copy (`updateBufferMappings:...`, `copyBufferMappingsFromBuffer:...`, `updateTextureMappings:...`, `copyTextureMappingsFromTexture:...`) |
| `concurrent` | `enc`, `cb`, `sel`, `other_sel`, `tid`, `other_tid` | a thread called a hooked method of an encoder while another thread was inside one (once per encoder) |
| `opaque_pass` | `cb`, `kind` (`render` / `parallel_render` / `accel` / `resource_state` / `ml` / `io_texture`) | an unrecorded non-compute encoder or IO texture load was created on command buffer `cb` (for Metal 3, `render` is only emitted for fallback/unrecorded paths while standard render encoders record draw dispatches; Metal 4 `MTL4RenderCommandEncoder` and `MTL4MachineLearningCommandEncoder` emit `opaque_pass`) |
| `ml_dispatch` | `cb`, `enc`, `pipeline`, `label`, `arg_table`, `heap`, optional `bufs` | an `MTL4MachineLearningCommandEncoder` dispatched a network |

#### Guard mode events

Opt-in live host-GPU race detection (`MTLREC_GUARD=1`, `airlean.recorder.recorder_env(..., guard=True)`),
consumed by Lean's host-race checker (`lean/AIRLean/Hazard/`, `airlean-bin hazardextcmd`, `host-race`). At each commit the recorder protects the
CPU pages of the command buffer's CPU-visible buffers (`mprotect(..., PROT_NONE)`) and
unprotects them on completion or host wait; the first CPU access to a protected page traps
once per flight, restores saved `orig_prot` via `mprotect(orig_prot)`, and records a `host_access` event.

| `ev` | Fields | Meaning |
|---|---|---|
| `host_access` | `uid`, `off`, `write`, `tid`, `cbs` | a trapped CPU access: the buffer (`uid` of its `buffer` event), the byte offset of the faulting address in it, read or write (ESR WnR), the thread, and `[[cb, status], ...]`: the command buffers whose buffers cover the page, with each command buffer's recorder-tracked `MTLCommandBufferStatus` copied at the trap (an integer, never null). One event per buffer that contains the address |
| `guard_efault` | `call` | reserved/reader-supported event for a syscall failing with EFAULT on a protected page (exit 3; not currently emitted by `interpose.m`) |

### GPU lines

`{seq, buffer, start, len, blob, status, unordered, pid, epoch}`: bytes `[start, start + len)`
of MTLBuffer `buffer` (a `buffer_id`) as dispatch `seq` read them, in blob `blob` of the
[blob store](#blob-store) (format 1: base64 `data` instead). `status` is the
`MTLCommandBufferStatus` of its command buffer (a Metal 4 command buffer has none: 4 when the
recorder's event after its commit fired); `blob` is null unless it is 4 (completed) and the
bytes were stored. One line per copy, written when the command buffer completes, so in
completion order. A binding of that buffer at offset `off` takes `[off - start, ...)` of the
copy cut at `length`, and `data_before` its first `off` bytes when `start` is 0;
of several copies of one buffer for one dispatch it takes the one whose `start` is the largest
not above `off`. `unordered` (only when not empty): the `seq`s of dispatches that may have run
between the copy and the dispatch (-1: one the recorder did not record), see below; a binding
whose copy has them is read with `data_valid` false and `unordered` in its extra fields. The
analysis then makes it valid up to the first byte that one of them may write
(`lean/AIRLean/Hazard/HazardBind.lean` `untaint`): a dispatch may write the whole
MTLBuffers it binds at arguments its AIR does not declare read-only
(`HazardBind.mayWriteBuffers`); a dispatch not recorded, without AIR, with heaps or textures, or
whose kernel can form pointers from data may write anything.

The recorder copies a binding on the GPU when its encode-time bytes are not final (the
[validity rules](#snapshot-validity) other than the re-check at commit, or a private buffer)
and the dispatch is a direct one. A copy kernel is dispatched into the program's own compute
encoder right before the program's dispatch: it is ordered after exactly the work that dispatch
is ordered after (the same encoder, fences, events, command buffer order and hazard tracking),
and the dispatch is ordered after the copy (a serial encoder orders consecutive dispatches; in a
concurrent encoder the recorder adds a buffer-scope barrier after its copies). So the copy holds
the bytes the dispatch read, except bytes written by work unordered with the dispatch: in a
concurrent encoder, the other dispatches since the encoder's last buffer-scope barrier and up
to its next one (the barrier orders those before the dispatch, but not before the copy), which
the GPU line lists as `unordered`; other unordered work (another encoder of the command buffer
without a fence, another command buffer or queue without synchronisation, the CPU) is a data
race of the program, which the [hazard checker](analyses.md#inter-dispatch-findings-airleanhazard)
reports, not marked here. The added barrier only adds ordering: it cannot change the result of a
program without data races. The copy reads the program's buffer and writes a buffer of the
recorder; the recorder then sets the program's pipeline and buffer indices 28-30 (the copy
kernel's) back from what the program set. None of this is in the events file or in `seq`. The
copied range is the one a CPU snapshot would take (the whole buffer when it fits the snapshot
cap, else a window); one copy serves every binding of the same range in a dispatch. What the
store keeps of the copies counts against `MTLREC_MAX_BYTES` (a launch planned before the
budget is reached still gets its copy); the staging memory in flight is capped
(`MTLREC_GPU_INFLIGHT`, default an eighth of the GPU's recommended working set, 1 to 4 GiB); a
binding that gets no copy is written with its CPU snapshot (inexact). `MTLREC_GPU_SNAPSHOT=2`
also copies the bindings whose CPU snapshot is valid, without `snap`, to compare the two.

The indirect arguments of a direct indirect dispatch (`dispatchThreadgroupsWithIndirectBuffer:`)
that are not final at encode time are copied the same way (12 bytes at the indirect offset).

Range copies (format 2.3): an `executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:`
call whose range (location and length, two uint32) is not final at encode time gets a copy of
those 8 bytes, dispatched into the program's encoder right before the call. Its line has no
`seq` but `icb_call` (the call's number, as in the commands' origin), `count` (the commands of
the indirect command buffer), `cmds` (`[index, seq]` of each command recorded for it),
`unseen` (runs `[lo, hi)` of commands the recorder did not see encoded) and `unordered`. In a
serial encoder the copy runs after the encoder's earlier work and before the call's commands
(measured; see [apple-gpu.md](apple-gpu.md), section 6), so it holds the range the call read; in a concurrent encoder
`unordered` lists the dispatches since the encoder's last barrier. Every command the call may
run is recorded as a candidate (`icb_range_pending` on its dispatch line, `icb_pending` on its
events). The native Lean reader (`lean/AIRLean/Rec/Recording.lean`, `icbRan`) keeps
a candidate only when the copy's command buffer completed, the copy has no `unordered`, its
range lies within `count` and holds the command; a candidate that did not run is also taken out
of the `unordered` of other copies. Otherwise none of the call's commands is analysed and
`gaps` says why (exit 3); a call with no line at all (its command buffer never completed)
shows as missing dispatch lines (exit 3). A call whose range the recorder cannot copy (GPU
copies off, the staging cap) is not recorded; Metal 4 GPU-written ICB ranges are copied with
the Metal 4 copy path (`mtl4_copy`) and carry `unordered` whenever encoder barriers do not order
the copy with surrounding work.

Metal 4 indirect arguments (format 2.3): `dispatchThreadgroupsWithIndirectBuffer:` and
`dispatchThreadsWithIndirectBuffer:` of an `MTL4ComputeCommandEncoder` whose arguments are not
final at encode time get a copy too (12 or 24 bytes), dispatched in the program's encoder right
before the dispatch with the recorder's own argument table and residency set (added to the
command buffer with `useResidencySet:`), after which the program's table and pipeline are set
back. Metal 4 orders nothing on its own: the copy and the dispatch run unordered with the
encoder's dispatches since its last `barrierAfterEncoderStages:` from dispatch (and blit, after
a copy or fill) to dispatch, listed as `unordered` (-1 for a copy or fill), and with those up
to the next such barrier. A copy of memory that other command buffers or earlier encoders may
still write is `unordered` [-1]: queue barriers, fences and events are not followed.

The bindings of the commands of an indirect command buffer (format 2.2) are copied the same way,
into the program's encoder right before its `executeCommandsInBuffer` call: the commands of the
call run after the copies and unordered with each other, so each copy lists the call's other
commands as `unordered` (a command not recorded as -1), and in a concurrent encoder the encoder's
group as for a dispatch. Metal 4 compute dispatch bindings are also GPU-snapshotted
(`encode_mtl4_gpu_snapshots` / `mtlrec_copy4_bytes`, carrying `unordered` when unbarriered).
Not copied: textures and the individual command bindings inside a Metal 4 indirect command buffer.

### Blob store

`REC.blobs` is an append-only sequence of records, each a 28-byte header and its stored
content:

| Bytes | Field |
|---|---|
| 0-15 | id: the first 16 bytes of SHA-256 over the kind byte followed by the content |
| 16-19 | content length (uint32, little-endian) |
| 20-23 | stored length (uint32, little-endian) |
| 24 | kind: 0 bytes, 1 manifest |
| 25 | codec: `0` raw (stored as is), `1` zlib, `2` `shuffle4+zlib` (4-byte byte-plane shuffle + zlib, default level `6`), `3` `lz4` (LZ4 raw block), `4` `shuffle2+zlib` (2-byte byte-plane shuffle + zlib for FP16/BF16, default level `6`), `5` `uniform-fill` (1-byte constant chunks with zero compressor allocations, selected automatically in `auto` mode). Controlled by `MTLREC_BLOB_CODEC=auto\|zlib\|shuffle4-zlib\|shuffle2-zlib\|lz4` (plus legacy alias `shuffle-zlib`) and `MTLREC_BLOB_LEVEL` (default `1`, or `6` for `shuffle4-zlib`/`shuffle2-zlib`). In `auto` mode, constant kind-0 chunks use codec `5`; other kind-0 payloads try raw, zlib, and (for length >= 64 unless zlib cut size by >= 80%) `shuffle4+zlib`/`shuffle2+zlib` |
| 26-27 | zero |

A line names a record by its id in hex (32 characters). Content that fits in a single 64 KiB
aligned block is one record of kind 0. Longer or cross-boundary buffer snapshots are cut on 64 KiB
boundaries counted from byte 0 of the buffer (format 2.5, `aligned-chunks`; non-buffer blobs such
as sources are cut from byte 0 of their own content), each piece a record of kind 0, and named by
a manifest record whose content is the chunks' ids in order. So windows of one large buffer bound
at different offsets share every interior 64 KiB chunk, successive snapshots of one buffer share
every chunk that did not change, and a repeated snapshot or source costs one id. Each process image writes a record once (several images may
write the same one; the reader keeps the first). The reader reads a record when it is used,
decompresses it and refuses it when it does not match its id; of a manifest it reads only the
chunks the bytes it needs span. A torn last record (the writer died) is dropped with a note.
`MTLREC_MAX_BYTES` counts the bytes the store and the dispatch file take on disk. Setting
`MTLREC_BLOB_FILE` (`record(..., shared_blobs=PATH)`) points multiple processes or test suites at
one shared append-only blob store: the recorder preloads existing record ids on start, appends new
records under `flock`, and records `blobs_path` on the `start` meta line (`airlean rec pack`
copies the blobs into `recording.jsonl.blobs` and strips `blobs_path`).

### After lines

`{seq, index, blob | data, status, pid, epoch}`: the bytes `[offset, alloc_length)` (i.e. from the
binding's `offset` to `MTLBuffer.length`) of buffer `index` of dispatch `seq` when its command
buffer completed (`status`, an `MTLCommandBufferStatus`).
When a blob store is open, the bytes are stored in `REC.blobs` and referenced by `blob` (32-char
hex id); older recordings or runs without a blob store use inline base64 `data`.
`blob`/`data` is null for a buffer the recorder could not read (a private buffer of a failed command
buffer, or one over the snapshot cap).

### Versions

`format_version` is "major.minor". A new minor version adds fields an older reader may
ignore; a new major version changes a field so that an older reader would read it wrong.
Features a reader must implement to read a recording correctly, even within a major version,
are listed in the start line's `requires`. AIRLean refuses a recording of a newer major version
or with a feature it does not know (exit 4: "AIRLean cannot use this recording ... update
AIRLean").

| Version | Adds |
|---|---|
| 0 | no format fields; `pid` only on meta and events lines, no `epoch`: an image started by `exec` counts `seq` from 0 again under the same keys |
| 1.0 | start line `format`, `format_version`, `requires`; `fmt` on dispatch lines; `write-failed` notes; non-finite function constants as strings |
| 1.1 | `pid` and `epoch` on every line of every file; keys are (`pid`, `epoch`, `seq`). Some 1.1 writers also write `icb` on barrier events, `library` lines and `enqueue` events |
| 1.2 | `requires: ["snapshot-validity"]`; `invalid` lines; `exec` and `exec-failed` lines; `unrecorded-child` and `late-load` notes; `host_signal` events; snapshots invalidated by more rules. Some 1.2 writers also write `env` on start lines, the `excluded` reason of `unrecorded-child` and `skipped` on dispatch lines |
| 1.3 | `REC.gpu.jsonl` and `snap` on bindings: GPU-side snapshots. Not in `requires`: a 1.2 reader ignores the file and reads those bindings as inexact |
| 2.0 | `requires: [..., "blob-store"]`: snapshots and sources of 1 KiB or more in `REC.blobs` (`blob` on bindings, `source_blob`, `blob` and `len` on GPU lines) instead of base64 in the lines; `fmt` 2. Some 2.0 writers also write `release` and `concurrent` events, `census` on exit lines, `unwaited` and `late-residency` notes, `resident` on resources, `caller_image`, `linked_blob`, `linked_libraries`, `binary_archives`, `textures`, `samplers` and `indirect_args` on dispatch lines, `mtl4` events, `cmd` and `cmd_len` on `unrecorded-child` notes, and the origin words `linked-functions` (complete provenance) and `function-table(unsupported)`. An older reader fails the replay of such a pipeline and leaves its linked calls unanalysed |
| 2.1 | `function_tables` and `preloaded_libraries` on dispatch lines, `libraries` in `compile_options`, the [dynamic library](#dynamic-libraries) entries, `table-changed` meta lines. A 2.0 reader ignores them: a launch with a table stays `function-table(unsupported)`, a call into a dynamic library stops its run |
| 2.2 | `icb_call` on dispatch events and `call=K` in the `icb(...)` origin word of an indirect command; GPU copies of an indirect command's bindings (with `unordered`). Nothing in `requires`: an older reader ignores `icb_call` (a serial encoder's commands of one call stay ordered) and reads the copies as it reads a direct dispatch's |
| 2.3 | `requires: [..., "icb-range"]`: candidate commands of `executeCommandsInBuffer:indirectBuffer:` calls whose range the GPU wrote (`icb_range_pending` on dispatch lines, `icb_pending` and `icb_call` on dispatch and barrier events) and the GPU copy of each call's range (GPU lines with `icb_call`); GPU copies of Metal 4 indirect arguments (`indirect_args` with `len` 24 for `dispatchThreadsWithIndirectBuffer:`). In `requires`: an older reader would read every candidate as a command that ran |
| 2.4 | `requires: [..., "mtl4-order"]`: Metal 4 ordering events (`mtl4` on `cb` and `enc`, `q` on `commit`, `after`/`before`/`vis` on `barrier`, `stages` on `fence_update`/`fence_wait`, `q_barrier`, `q_signal`, `q_wait`). In `requires`: an older reader would ignore Metal 4 barriers and queue events and apply Metal 3 hazard tracking to Metal 4 passes |
| 2.5 | `requires: [..., "aligned-chunks"]`: buffer snapshot blobs cut on 64 KiB boundaries relative to byte 0 of the buffer rather than the start of the snapshot range, so the first chunk of a manifest may be shorter than 64 KiB and windows of one large buffer bound at different offsets share interior 64 KiB chunks |

Older recordings are read as follows: a line without `epoch` is epoch 0; a dispatch line
without `pid` takes it from `origin`; after lines without `pid` match no dispatch; an image with
two start lines (an exec before 1.1) gets no extents and no counter checks; the snapshots of
1.1 and older recorders are all inexact; an image of a recorder older than 1.2 also ends when a
later image of its pid shows that it exec'd.

Format 2.0 is frozen ([compat.md](compat.md#stability)): later 2.x versions only add, and
every version in this table stays readable. A new version adds a row here and a recording to
the corpus below; `tests/test_lean.py` checks the recording schema contract.

The compatibility corpus `tests/fixtures/formats/` holds one small recording of each version,
made by that version's recorder from `tests/fixtures/formats/program.py` (the metallib and
interpreter paths are rewritten to `/corpus/...`).
`tests/fixtures/golden-v0.1/` holds the recordings of the MLX programs in `docs/examples/` made by the
v0.1 recorder (format 1.2), paths rewritten the same way; both corpora are read by the native Lean
recording reader and regression tests (`airlean-test native-suite`, `tests/test_lean.py`).

### Reader policy

The same for every file:

- A line that is not a JSON object, or that lacks what its file needs, is corruption: exit 4,
  naming the file and line.
- Except the last line of a file: a process that died while writing leaves it torn. It is
  dropped with a warning.
- Keys the reader does not know are kept (`Dispatch.extra`, `BufferBinding.extra`) and written
  back.
- A `library` line whose file has changed since (size or sha256) is refused with exit 4: its
  kernels would be analysed in a version that did not run. A file that is gone is only noted.
- Gaps make the run untrustworthy (exit 3), one `recording:` line each in the coverage block:
  `write-failed` notes; a hole in an image's `seq` (from 0 in an image with a start line, up to
  the exit or exec line's `dispatches`) or `n`; an image with a start line or dispatches but no
  exit or exec line; a meta file without a start line; a dispatch without its events line or
  the reverse; `unrecorded-child` notes (except `excluded`, `protected`/`hardened`
  `/System/Library/.../MTLCompilerService`, and a shell whose complete `cmd`
  runs only allow-listed GPU-free helpers such as compilers, `sysctl` or `uname` in `lean/AIRLean/Rec/`) and `late-load` notes;
  operations of never-committed command buffers in an image without an exit line. No ordering
  verdict is drawn across a gap in an image's events. The meta and after files have no counter: a line deleted from their middle
  is not seen.

Files are read line by line: recordings reach gigabytes.

### Validation

`airlean rec validate` (`lean/AIRLean/Rec/Validate.lean`, dispatched by `airlean-bin reccmd`) checks a recording from elsewhere (a bug report,
another machine, an edited file) beyond what reading needs. Every value must be one the recorder can write:

- types: each field this page defines has its type (3 integers for `grid`, a bool for
  `data_valid`, strict base64 for bytes, a known `dispatch_kind` and `library_kind`, the
  fields of each meta phase and event); fields it does not define are not checked;
- lengths within allocations: `offset + length <= alloc_length`, `data` within `length`,
  `data_before` within `offset`, `extent` within the allocation, a pointer fixup within the
  bytes it patches, an after snapshot within its binding, a GPU snapshot within its buffer's
  allocation;
- blob references: every id a line names is a record of the store with the length the line
  gives, and a binding's `blob` reaches its `offset`;
- budgets: no byte count above 2^40 (more memory than any Mac has), no string above 64 KiB
  (512 KiB for `mark.label`, 256 MiB for `source`);
- grid limits: every grid and threadgroup size below 2^64 (the API's `NSUInteger`). A launch
  beyond the device's limits is a recorded bug (`launch-limit`), not corruption;
- unique keys: no dispatch (`pid`, `epoch`, `seq`) or event (`pid`, `epoch`, `n`) twice in an
  image with an epoch.

It also gives the validity provenance of every binding, why its snapshot is or is not exact:
`exact`; `window` (larger than the snapshot cap); `not captured`; `stale when encoded` (the
recorder's rules above); `changed before commit` (an `invalid` line); `uncommitted command buffer`
(an image with `commit_recheck: true` and no `cb-checked` line for the dispatch's command buffer);
`older recorder` (format 1.1 or older); `no start line` (a recorder-written line read without its meta file); for a
binding with `snap: gpu`: `exact (GPU)`, `window (GPU)`, `GPU copy missing` (no usable GPU
line), `GPU copy unordered`. The recorder does not write which of its rules made a snapshot
stale.
