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
   ([findings.md](findings.md)).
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
`airlean/record/pyhook/` tensor-extent hooks.

`lean/lakefile.toml` builds two multicall Lean 4 binaries:

- **`airlean-bin`** (built by default and bundled stripped at ~31.3 MB in the macOS arm64 wheel)
  dispatches **22 compiled subcommands** (all 22 in `airlean.lean.exe.EXES` / `PROD_SUBCMDS` in
  `airlean/lean/exe.py` and exposed via POSIX shims): `cli` (full native CLI & pipeline),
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
 recorder: airlean/record/interpose.m (built and injected by airlean/record/recorder.py or metal_host.m)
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
| `airlean/record/interpose.m` | Objective-C dylib. Swizzles the methods of the concrete device, library, compute/render/mesh pipeline, encoder (compute, render, acceleration-structure, blit, Metal 4 ML) and command buffer classes. Records runtime-compiled sources, metallib paths, function constants, bindings and snapshots (with `.blobs` format 2 codecs `0`–`5`), acceleration-structure builds, dispatch/draw sizes, and the ordering trace ([recording-format.md](recording-format.md#events-lines)). Marks a snapshot invalid when an earlier dispatch of an incomplete command buffer may have written the buffer, or while waiting on an unsignalled event. Follows indirect command buffers (CPU-encoded and GPU-written `icb_exec`). |
| `airlean/record/recorder.py` | Builds the recorder dylib (`out/cache/record/`), injects it, and runs recorded programs. |
| `airlean/record/pyhook/` | `sitecustomize.py` (with `_airlean_site.py`) for recorded Python processes: reports PyTorch MPS tensor extents (`_airlean_torch_extents.py`) and MLX `mx.fast.metal_kernel` extents, inline sources, and `mx.eval`/`array.item` attribution (`_airlean_mlx_kernels.py`). Self-contained; never imports `airlean`. |
| `airlean/cli/__init__.py`, `airlean/__main__.py`, `airlean/__init__.py` | Frozen `pip`/CLI entrypoint launching `airlean-bin cli` and re-exporting the public Python API. |
| `airlean/analyze.py`, `airlean/api.py`, `airlean/client.py`, `airlean/dispatch.py`, `airlean/errors.py`, `airlean/paths.py`, `airlean/pytest_plugin.py` | Frozen public Python SDK (`check`, `capture`, `run_pipeline`, `load_jsonl`, `Dispatch`/`Finding`, exit codes, `airlean.client` recorder hooks, `out/` path resolution, and `pytest --airlean` plugin; [api.md](api.md)). |
| `airlean/lean/exe.py` | Locates `airlean-bin` (22 subcommands in `PROD_SUBCMDS` = `EXES`) and `airlean-test` (`TEST_SUBCMDS`), verifies SHA-256 source/binary freshness stamps, creates POSIX shims, locates `cadical`, and strips `DYLD_*`/`MTLREC_*` with a 120 s timeout for JSON helper calls. |
| `airlean/hw/profiles/*.json`, `airlean/examples/*.py` | 8 declarative Apple Silicon hardware profiles (synced into `Verdict/HwProfiles.lean` and `docs/compat.md` by `scripts/sync_hw_profiles.py`) and 6 bundled wheel demo/example scripts. |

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
| `tests/` | 8 root pytest files (~587 lines, 28 fast tests): `conftest.py`, `test_native_suite.py` (invokes all 37 `airlean-test native-suite` suites), `test_contracts.py` (frozen `tests/contracts/api-v1.json` & CLI/API contracts), `test_native_cli_e2e.py`, `test_regression_bugs.py`, `test_recorder_and_api.py`, `test_metal_host.py`, and `test_docs_and_hygiene.py`, plus `contracts/`, `data/`, `fixtures/`, `golden/`, `kernels/`. |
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
| A-AIR | `air.*` semantics match the hardware | GPU differential tests (`tests/test_metal_host.py`, stage D), the MSL specification, and the measurements of [apple-gpu.md](apple-gpu.md) |
| A-MEM | race-free kernels run sequentially consistently | specification 6.10.1; no formal Metal memory model is published |
| A-FP | safe-mode float arithmetic is correctly rounded; math functions are within the specification's accuracy table | specification, GPU differential tests |
| A-SAME | the analysed AIR is the AIR that runs | extracted from the shipped metallib; captured source and options; the library manifest refuses a metallib changed since recording ([recording-format.md](recording-format.md)) |
| A-LEAN | the Lean kernel, Lean core and the axioms `propext`, `Classical.choice`, `Quot.sound` are sound | Lean's small kernel; `lean/AxiomAudit.lean` (`2,082` theorems, `105,405` constants) and `lean/StatementsAudit.lean` (`77` headline theorems) show no other axiom ([lean.md](lean.md#axioms)) |
| A-LEANC | the Lean compiler and runtime run the executables as their definitions say | Lean's own tests; `scripts/lean_interp_crosscheck.py` and the 37 suites of `airlean-test native-suite` compare executable answers against frozen expectations and proofs |
| A-MODEL | the Lean model of AIR matches the hardware | as A-AIR, plus `scripts/lean_interp_crosscheck.py` and `airlean-test native-suite` |
| A-JSON | inputs and observations passed between `metal_host.m` and Lean match faithfully | Lean reads recordings, certificates and `.ll` files itself (`lean/AIRLean/Rec/`, `lean/AIRLean/IR/`, `lean/AIRLean/Native/RecReader.lean`); JSON contracts are pinned by `tests/test_contracts.py` and `airlean-test native-suite` |
| A-STALE | the executable that runs is built from the current Lean sources | SHA-256 source/binary freshness stamps checked by `airlean/lean/exe.py` for `airlean-bin` / `airlean-test` (and `libleanshared.dylib` in wheels) |
| A-BACK | Apple's AIR-to-machine-code translation preserves meaning | none: differential testing only (stage D, random kernels in [apple-gpu.md](apple-gpu.md) 4.11); where the GPU's result differs from the AIR's meaning, the evaluator models the measured behaviour ([apple-gpu.md](apple-gpu.md)) |

## Validation of the tool

- **Compiled native Lean test suites** (`lake exe airlean-test native-suite`, invoked by
  `tests/test_native_suite.py`): 37 compiled suites in `lean/CmdTest/NativeSuite.lean` and
  `lean/CmdTest/NativeSuiteWaves.lean` covering parser, IR, Stage B/C evaluator, taint, witness
  replay, hazards, Metal API rules, verdicts, Wave 1–9 checkers, and native CLI.
- **Known-bug & false-positive regression** (`tests/test_regression_bugs.py`,
  `tests/test_native_cli_e2e.py`): fixed upstream bug fixtures are found on buggy kernels and
  disappear on fixed twins; negative controls and false-positive regressions stay clean.
- **Frozen contracts & hygiene** (`tests/test_contracts.py`, `tests/test_docs_and_hygiene.py`,
  `tests/test_recorder_and_api.py`): pins `tests/contracts/api-v1.json`, exit codes, hardware
  profile sync, `arch_lint.py`, `prepublish_audit.py`, and recorder/Python API contracts.
- **GPU & Metal host checks** (`tests/test_metal_host.py`, `airlean doctor --probes`,
  `airlean selftest`): verifies `lean/ffi/metal_host.m`, per-run GPU validation & ordering
  canaries (planted OOB and race kernels paired with clean twins), and Stage A/D hardware behavior.
- **Tier guards & verdict seals** ([findings.md](findings.md#tier-guards)): every CONFIRMED or
  DEFINITE finding must carry its producer's evidence and a verified `AIRLEAN_SEAL_LOG` seal.
- **Lean cross-checks & proof audits** (`scripts/lean_interp_crosscheck.py`,
  `scripts/lean_forbidden.py`, `scripts/lean_mutants.py`, `lean/AxiomAudit.lean`,
  `lean/StatementsAudit.lean`): checks executable semantics against proofs, enforces zero
  forbidden primitives and zero `partial def`s under `lean/AIRLean/`, and validates proof
  resilience under mutation.
- **Benchmark** ([benchmark.md](benchmark.md)): historical re-detection, held-out, and
  planted-defect measurements of how many bugs of `BUGS.md` the tool detects and how many
  CONFIRMED/DEFINITE findings appear on clean controls (`0`).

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
