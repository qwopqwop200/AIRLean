# Architecture

AIRLean analyzes Apple Metal GPU workloads (Swift/C++/Rust/Python apps, standalone `.metal`/`.metallib`,
compute, render/mesh, raytracing, IOSurface video, WebGPU/Naga/Tint, Metal 4, and ML frameworks such
as MLX, PyTorch MPS, llama.cpp/ggml, tinygrad, and candle) by recording real launches from unmodified
programs and replaying them on the GPU and in a compiled Lean 4 AIR evaluator. Every `CONFIRMED` or
`DEFINITE` finding is decided by a compiled Lean 4 binary against machine-checked proofs, hardware
profiles, and explicit trust-base assumptions. Unproved cases fail closed to `SUSPECT`.

![AIRLean architecture pipeline](assets/pipeline.svg)

## Goals, non-goals, and design decisions

Goals are to detect real bugs in Metal compute, render/mesh, raytracing, Metal 4, and translated AIR
([bugs.md](bugs.md)), analyze shipped binaries without modifying target code, aim for zero false
positives at `CONFIRMED`/`DEFINITE` tiers within the trust base, recorded launch, and active
hardware profile ([analyses.md](analyses.md)), and validate detection on pre-fix upstream bugs
paired with clean fixed twins.

Non-goals are bit-exact texture filtering (`sample`/`gather`), Stage B evaluation of custom
raytracing user payload pointers, verifying kernel generators instead of emitted launches, and
proving Apple's AIR-to-GPU backend correct (checked differentially via Stage D).

| Decision | Rationale |
|---|---|
| Record real launches instead of hand-written specs | Many defects live in host launch arguments. Synthetic grids produce false races ([bugs.md](bugs.md)). |
| Analyze shipped AIR from `.metallib` or captured source | Recompiling upstream source does not guarantee identical bitcode. |
| Use GPU replay (Stage A) as detector and input reconstructor | Metal Shader Validation catches GPU OOB on single-dispatch replay from recorded buffer snapshots. |
| Report `poison`/`undef` at observable uses with taint tiers | LLVM legally hoists `nsw` arithmetic and leaves `undef` lanes. Creation-time trapping rejects valid code. |
| Bit-exact float math in Stage B with tolerances in differential fuzzing | Stage B needs concrete bits for addresses and branches. ULP budgets belong at the API level. |
| Lean is the sole decider of `CONFIRMED` and `DEFINITE` | Rules split between two languages drift. Unchecked findings are capped at `SUSPECT`. Missing or stale binaries exit `4`. |

## Lean-native core and Python boundary

All CLI parsing, recording reading, AIR compilation/disassembly orchestration, Stage B/C
evaluation, Stage A/D Metal host coordination, inter-dispatch hazard analysis, differential
fuzzing, reporting, caching, and verdict gating live in compiled Lean 4 (`lean/`). Python
(`airlean/`) has zero third-party runtime dependencies and is restricted to the frozen CLI/SDK
launcher, `pytest --airlean`, `airlean/interpose/` launcher, and `pyhook/` tensor-extent hooks.

| Component | Scale | Contents & role |
|---|---|---|
| Lean 4 workspace (`lean/`) | `399` `.lean` files (`152,607` lines), with `359` (`139,787` lines) under `lean/AIRLean/`, `33` (`8,114` lines) under `lean/Cmd/`, and `2` (`1,741` lines) under `lean/CmdTest/` | Pipeline, evaluators, Stage C symbolic engine, hazard/API/overflow/fuzz checkers, reporting, and proof library ([lean.md](lean.md)). |
| `airlean-bin` (`AirleanBin`) | `244` reachable `.lean` files (`90,523` lines), `20` subcommands | Bundled stripped in the `macosx_15_0_arm64` wheel. Hosts `cli`, `nativecli`, `metallibparse`, verdict-sealing deciders (`verdictcheck`, `airlean-check`, `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`, `leaneval`), `coveragecheck`, `nancheck`, `monitorcheck`, and 6 Core Engine subcommands (`reportcmd` 12 ops, `enginecmd` 9 ops, `reccmd` 8 ops, `hazardextcmd` 12 ops, `explainperfcmd` 6 ops, `utilcmd` 11 ops). That is `58` JSON-RPC ops total including `ping` (`52` non-ping). |
| `airlean-test` (`AirleanTest`) | `13` subcommands, `16` native suites | Standalone test runners plus `native-suite` (`lean/CmdTest/`, built `-O0`). Not shipped in wheels. |
| Python boundary (`airlean/`) | `11` `.py` files (`3,601` lines), stdlib-only | Frozen CLI/SDK entrypoints, POSIX shim & SHA-256 stamp checker (`lean.py`), `pytest --airlean`, `airlean/interpose/` (`9` `.m` units + `internal.h`, `18,971` lines), and `pyhook/`. |
| Metal host & profiles | `lean/ffi/metal_host.m` (`5,746` lines), `8` `lean/profiles/*.json` | Standalone Objective-C GPU host outside Lean's TCB (persistent `--serve` supervisor/worker and one-shot JSON over `IO.Process`) and chip profiles synced to `Verdict/HwProfiles.lean`. |
| Tests & scripts | `tests/`, `5` scripts | `tests/{conftest,test_airlean}.py`, `tests/api-v1.json`, `tests/fixtures/regress/`, `scripts/{preflight.sh,audit.py,lean_verify.py,release.py,sync_hw_profiles.py}` + `tsan_stress.m`. |

The shared IR infrastructure separates runtime code from proofs.

- `AIRLean/JsonUtil.lean` and `Cmd/JsonRpc.lean` share JSON codecs and persistent batch IPC.
- `AIRLean/IR/LowerDefs.lean` and `IR/Lower.lean` implement canonical Core AIR lowering and
  equivalence proofs.
- `AIRLean/IR/EvalDomainDefs.lean` and `IR/EvalDomain.lean` share vector, aggregate, GEP, integer,
  and CFG domain lifting for the evaluators.
- `AIRLean/IR/CoreExecDefs.lean` and `IR/CoreExec.lean` provide the policy-parameterized BV
  execution core used by `Symb/SymEval.lean`.
- Runtime `*Defs`/`*Core`/`*Keys` modules keep proof-only modules out of `AirleanBin`'s transitive
  closure. All Metal/OS FFI lives outside Lean's TCB in `lean/ffi/metal_host.m`.

## Data flow

`airlean check PROGRAM` records then analyzes. `airlean analyze REC` analyzes an existing
recording. Both run `airlean-bin cli` (`AIRLean/Native/CliArgs.lean` -> `Pipeline.lean`,
`Cmd/NativeChecks.lean`). The default pipeline settings (`NativeCli.lean` / `Pipeline.lean`) are
`repeats = 3`, `workers = 8`, `maxTgs = 16` (`4` under `--quick`), `maxStepsPerThread = 100,000`, and
`diffexec = false` unless `--diffexec` is passed. AIR extraction and dispatch analysis run over a
parallel work-stealing pool backed by a locally-scoped `EvalCache` (in-memory parsed AIR and
prepared-program LRU) and content-addressed `.represented` deduplication (disabled under
`--strict-complete` or `--require-coverage`). `EvalDriver.lean` also supports auto-sparse 64 KiB
paged buffers for exact buffers `> 512 KiB` when `findings_only`, `no_memory`, and `tg_threads <= 1`
are set without atomics (not enabled by `Pipeline.buildRecordedCaseInMemory`). Stage A reuses a
persistent `airlean-metal-host --serve` supervisor/worker
with completion-handler stderr fencing, LRU library/PSO caches, batched `nondet_repeats`, and
zero-copy `pread` `blob_path`.

```text
program (MLX, PyTorch, C++, Swift, Rust, ...)
  |  DYLD_INSERT_LIBRARIES -> airlean/interpose/ (recorder.py / metal_host.m --record)
  v
REC (.jsonl, .meta.jsonl, .events.jsonl, .gpu.jsonl, .blobs)
  |  AIRLean/Rec/Recording.lean + AIRLean/Rec/Case.lean + FinderCase.lean
  v
Per-launch pipeline (`Pipeline.lean` & `Cmd/NativeChecks.lean`, work-stealing pool + `EvalCache` + `.represented` dedupe):
  +-> Stage A: Metal GPU compute & offscreen render replay (`MetalHost.ServePool` -> `metal_host.m --serve`, fallback `MetalHost.runReplay` -> `--replay`)
  |     Metal Shader Validation (`Verdict.StageA`, multi-stage render attribution) + batched `nondet_repeats` (default 3)
  +-> Stage B: Lean 4 AIR evaluator (`LeanEval.run`) + static AIR lints (`Verdict.Lint`, `Sem/QuadUniform`, `Sem/MeshCheck`)
  |     compute, vertex/fragment/object/mesh, tile (`imageblock`), VFT (`[[visible]]`), IFT (`[[intersection]]`)
  |     preserves `function_constants`, `threadgroup_memory`, `pointer_fixups`, `texture_fixups`, extents, views, CPU render ICBs
  +-> Stage C (`--symbolic`): `LeanEval.symb` all-threads SAT/LRAT check
  +-> Stage D (`--diffexec`): `LeanEval.dxRun` + `Verdict.StageD` GPU-vs-interpreter diff
  v
Automatic `.events.jsonl` hazard checks (`Hazard/TraceExtract.lean`, `TraceParse.lean`, `HeapAlias.lean`, `RenderPassCheck.lean`, `RaytraceCheck.lean`):
  launch-limit, GPU-error, multi-op `dispatch-race` & heap-alias (`device` + `constant`, fail-closed), render-pass & Metal 4 RT `accel_op`/`q_barrier`
  v
Fail-closed verdict gating (`Pipeline.gateAndSealFindings`):
  Verdict.Guards (`violation`, preview `gate`, `hwGateWith`, `assumptionGateJson`, `known`)
  + `Pipeline.enforceSeals` / `Verdict.Seal` (`verifySeals`, `AIRLEAN_SEAL_LOG`) + `Pipeline.formatPipelineResult` (text/JSON) & `Report.Formats` (SARIF/JUnit/GitHub/MD/HTML/Xcode/suppress-TOML)

Standalone `airlean-bin` deciders & CLI subcommands:
  `hazardcheck`, `apicheck`, `overflowcheck`, `nancheck` (`airlean nan-origin`),
  `monitorcheck`, `coveragecheck`,
  `fuzz` (standalone Metal kernel + `--target torch|mlx` differential fuzzer -> Lean `Fuzz.answerAll` + `FuzzGate`),
  `kernel`, `metallib-audit`, `explain`, `export`, `report-fp`, `verify`, `diff`, `merge`, `stream`
```

## Stage B semantics and limits

Stage B (`Sem/Finder.lean`, `leaneval`) and witness replay (`Check/Replay.lean`, `airlean-check`)
share one AIR semantics.

| Aspect | Semantics |
|---|---|
| Values | Fixed-width `BitVec` integers, plus bit-exact IEEE floats and macOS 27 packed FP8 (`E4M3`/`E5M2`), FP4 (`E2M1`), and `UE8M0` scales (`Sem/PackedFloat.lean`). `air.compile.denorms_disable` flushes fp32 subnormals to zero. `Sem/SpecUlp.lean` encloses fp32 transcendentals in ULP intervals for ordered comparisons, while straddling branches are capped at `SUSPECT`. GPU tables (`--math`, `--rcp`) refine exact values. |
| Memory & extents | Per-byte initialization state. Pointers are `(alloc, offset, addrspace)`. Device buffers span the full `MTLBuffer` for negative-stride views. Bytes outside `BufferBinding.extent` read stale (`oob-tensor` on observable use). Buffers `>= 256 MiB` build sparse stores in `Rec/Case.lean`, and `Sem/EvalDriver.lean` auto-pages exact buffers `> 512 KiB` in 64 KiB chunks when `findings_only`, `no_memory`, and `tg_threads <= 1` are set without atomics. |
| Stored GPU pointers & bindless | Host-written device addresses in buffers, `setBytes`, or depth-2/3 resources (`pointer_fixups`, `resources`), plus bindless `useResource(s):stages:` / `useHeap(s):stages:` and reflection-verified `texture_fixups` (applied strictly in Stage B/D replay with zero static heap-dump false positives), resolve to target allocations. Unresolvable addresses yield `SUSPECT` `unresolved-pointer`. |
| Taint & multi-fill | Generated bytes, derived values, and writes under tainted branches/addresses are tainted, falling back to allocation-wide (`MonitorCore.taintWhole`) or all-writable (`MonitorCore.taintEverything`) taint (cumulative fallback bytes above `Finder.mwBudget` = 256 MiB set `mw_saturated` in `leaneval` output). Any `DEFINITE` Stage B finding on a launch with generated bytes (`la.gen`) replays on the witness TG via `AIRLean.Check.Replay.replay` across three alternate fills (`zero`, `ones`, `max`), running earlier TGs up to `--max-releases` only if the witness TG spin-waits, and keeps `DEFINITE` only if every fill confirms it. Standalone `airlean kernel` marks synthetic zero-filled buffers `generated` so data-dependent faults stay `SUSPECT`. |
| Poison & undef | Reported at observable uses (address, branch, divisor). Data-only overflow is capped at `SUSPECT`. |
| Scheduling & atomics | Threads run to barriers, `simdgroup_barrier`, SIMD collectives, or exit. Per-interval access sets decide races (including intra-TG texture races and `imageblock` barriers using `mem_threadgroup_imageblock` bit 8 separated from `mem_threadgroup`). `Check/SyncRace.lean` certifies races beside fences and ordered atomics for all valid `rf`. Spin-waits polling unchanged locations yield. An earlier TG waiting on a later TG reports `SUSPECT` `occupancy-hang`. |
| Graphics, tile, VFT & raytracing | `Sem/Render.lean` handles vertex/fragment/object/mesh builtins and intrinsics (`vertex_start`, `base_vertex`, `base_instance`, blob-backed `index_buffer`, primitive-restart `0xFFFF`/`0xFFFFFFFF`, exact built-ins, non-exact interpolated inputs, and the 10 approximate raytracing builtins in `approxBuiltins`), while `airlean/interpose/`, `Sem/EvalDriver.lean`, `Check/ReplayDefs.lean`, and `Native/Pipeline.lean` handle `mesh_threads` grid parity, tile shaders (`dispatchThreadsPerTile:`, `imageblock`), CPU render ICBs (`MTLIndirectRenderCommand`), and Metal 4 render/mesh/tile PSOs (`MTL4RenderCommandEncoder`, `MTL4Compiler`/`MTL4Archive`, `MTL4CommandAllocator`, `setColorAttachmentMap:`). `IR/Devirt.lean` (`mergeLinkedAirChecked`) merges `[[visible]]` VFTs and custom `[[intersection]]` IFTs with `!N`/`#N`/`%type`/`internal` alpha-renaming, `Native/Pipeline.lean` evaluates custom `[[intersection]]` IFT bodies as secondary Stage B dispatches, and `Sem/Raytracing.lean` provides `rtOps` and marks standard intersections conservative `Lvl.apx` (`checkNoCustomIft` rejects custom IFTs/payloads inside standard intersections). |
| Threadgroup sampling | Stage B sampling (`Engine/Sampling.lean`) unconditionally caps executed TGs at `maxTgs` (`16` by default, `4` under `--quick`), deterministically selecting origin/last corners, shape/power-of-2 edges, midpoints, and uniform-stride interior TGs (`strideInteriorTgs`). Cross-TG races check executed TGs. |
| Not analysed | Texture formats outside [apple-gpu.md](apple-gpu.md), Metal 4 tensor ops other than `matmul2d`/`convolution2d`, `/System/` code without `--apple-air`, unordered or missing GPU indirect-arg or ICB-range snapshots, unrecorded function pointers/dynamic libraries/linked functions, and custom raytracing user payload pointers. |

## Trust base, validation, and open risks

| ID | Assumption | Support |
|---|---|---|
| `A-PARSE` | Lean's parser reads `.ll` faithfully | `IR/ParseProof.lean` (lexer/CanonTy/WF) + `native-suite` & `airparse` |
| `A-AIR` / `A-MODEL` | `air.*` semantics and Lean models match hardware | Stage D differential tests, MSL spec, [apple-gpu.md](apple-gpu.md), `lean_verify.py crosscheck` |
| `A-MEM` | Race-free kernels run sequentially consistently | MSL 6.10.1 (no published Apple formal memory model) |
| `A-FP` | Safe-mode float arithmetic is correctly rounded | IEEE 754, GPU differential tests |
| `A-SAME` | Analyzed AIR is the AIR that ran | Shipped `.metallib` SHA-256 manifest (`Rec/Recording.lean`, mismatch exits `4` in `analyze`) + `bitcode_sha256` hash (`Rec/Metallib.lean` + `Rec/Cert.lean`, mismatch returns `cannot check` / exit `3` in `airlean verify` / `airlean-check`) |
| `A-LEAN` / `A-LEANC` | Lean kernel, 3 standard axioms, compiler & runtime | `AxiomAudit.lean` (`1,427` theorems, `75,089` constants), `StatementsAudit.lean` (`60` headline contracts), `leanchecker` |
| `A-JSON` / `A-STALE` | Host-to-Lean wire JSON and binary freshness | Native reader (`Rec/`), `tests/test_airlean.py`, SHA-256 `.airlean` bundle stamps |
| `A-BACK` | Apple's AIR-to-GPU backend preserves semantics | Differential testing only (Stage D, [apple-gpu.md](apple-gpu.md)) |

Validation combines `airlean-test native-suite` (`16` suites), `tests/test_airlean.py`, buggy/fixed
pairs, built-in Stage B/`airlean-check` demo plus `airlean-metal-host --info` device probes
(`airlean doctor --probes`, `airlean selftest`), `AIRLEAN_SEAL_LOG` verification,
`scripts/audit.py --forbidden lean`, `AxiomAudit.lean`, `StatementsAudit.lean`,
`lean_verify.py crosscheck` (`27` JSON-RPC golden cases + CLI/solver checks), and
`lean_verify.py mutants` (`67` mutants, with an `11`-mutant CI subset). Open risks are that coverage
is per recorded launch (other shapes require fuzzing or symbolic sizes), AIR shifts between macOS
releases, `A-MEM` lacks a formal vendor model, and TG sampling bounds very large grids.

## Recording format (v2.5)

`airlean/interpose/` writes format `2.5`. Compiled Lean 4 (`Rec/`, `Hazard/`, `Native/RecReader.lean`)
is the sole reader for the analysis pipeline, sidecars, and blob store, while Python
(`airlean/analyze.py::load_jsonl`, used by `record()`/`analyse()`) still parses dispatch JSONL lines
into `Dispatch` objects. JSONL schemas live in [schema/recording-v2.json](schema/recording-v2.json).
Files are UTF-8 JSONL (except binary `REC.blobs`), mode `0600` (`libs/` and Python-created folders
use `0700`, while `airlean record` via `metal_host.m` `ensure_parent_dir` uses the process umask),
with locked multi-process appends (failed writes truncate and log `write-failed`). Every line carries
`pid` and `epoch` (`CLOCK_MONOTONIC_RAW` ns at init, fresh on `exec`/`fork`). `seq` (dispatches)
and `n` (events) count from `0` per `(pid, epoch)` without gaps. The reader streams dispatches and
lazy-loads blobs (`<= 64 MiB` resident). Direct `fork`/`exec`/`posix_spawn` children inherit
`DYLD_INSERT_LIBRARIES` (`unrecorded-child` in `lifecycle.m` logs protected, excluded, environment,
or hardened children, which `Recording.readMeta` currently ignores). Out-of-process XPC/`launchd`
GPU helpers are not intercepted.

| File | Written | Contents |
|---|---|---|
| `REC` | always | Dispatch lines keyed by `(pid, epoch, seq)` |
| `REC.meta.jsonl` | always | Process lifecycle (`start`, `exit`/`crashed`, `exec`/`exec-failed`), `library`, `invalid`, `cb-checked`, `table-changed`, `mark`, `extent`, `build-failed`, `ml_dispatch`, `program-exit`, `note` |
| `REC.events.jsonl` | unless `MTLREC_EVENTS=0` | Ordered host API trace keyed by `(pid, epoch, n)` |
| `REC.gpu.jsonl` | with snapshots unless `MTLREC_GPU_SNAPSHOT=0` | GPU-copied bindings, indirect args, and ICB ranges |
| `REC.blobs` | with snapshots or `MTLREC_AFTER=1` | Append-only content-addressed binary blob store (codecs `0`-`5`, 64 KiB aligned chunks) |
| `REC.after.jsonl` | with `MTLREC_AFTER=1` | Post-completion buffer bytes `[offset, alloc_length)` (`null` for private buffers on failed CBs or over `MTLREC_SNAPSHOT_MAX`, while CPU-visible buffers within the cap still snapshot) |
| `libs/` | on in-memory metallib load | `<first 12 bytes of sha256>.metallib`, shared by recordings in the folder |

### Dispatch and binding fields

| Group | Fields (`Dispatch` / `BufferBinding`) |
|---|---|
| Identity & code | `fmt` (`2`, dropped on read), `seq`, `command_buffer`, `pid`, `epoch`, `kernel`, `library_kind` (`metallib`/`source`/`unknown`), `library_path`, `source`, `source_blob` (if `>= 1,024` UTF-16 units), `compile_options` (+ dynamic `libraries`), `function_constants` (`idx -> {type, value, raw}`, `"inf"`/`"-inf"`/`"nan"`), `caller_image`, `loader_image` |
| Launch & ICB | `dispatch_kind` (`threads`/`threadgroups`/`indirect`/`icb_exec`/`render`/`tile`), `grid`, `threads_per_threadgroup`, `indirect_args` (12 B, or 24 B Metal 4), `icb_range_pending` (`{call, cmd}`), `threadgroup_memory`, `origin` (`rec:pid=N` + `mtl4`, `render`, `tile`, `indirect(...)`, `icb(...)`, `linked-functions`, `*(unsupported)`), `icb_exec`, `icb_fixups`, `pso_fixups`, `icb_pipelines`, `icb_resources`, CPU render ICBs (`MTLIndirectRenderCommand`), `stage`, `render`, `tile` (for `dispatchThreadsPerTile:`, while Metal 4 `setColorAttachmentMap:` remaps `color_write_mask` on `render_draw` events), `skipped` (`dedupe`/`budget`) |
| Arguments & pointers | `buffers`, `bytes_args` (`{index, data[, attribute_stride]}`), `nil_buffers`, `resources` (`index: -1`), `pointer_fixups` (depth-3 BFS `{in, index/buffer, offset, target, target_offset[, aliases]}`), reflection-verified `texture_fixups`, `private_unscanned_{buffers,resources}` (`>= 8 B`), `textures` (layout + optional `uid`/view/IOSurface/backing-buffer fields), `samplers` |
| Linked & pipeline | `linked_blob`, `linked_functions`, `linked_groups`, `linked_libraries`, `preloaded_libraries` (`MTLDynamicLibrary` with `install_name` + origin), `function_tables` (`{index, size, entries}`), `binary_archives`, `pipeline_options`, `pipeline_stats`, `acceleration_structures`, `rt_has_ift` |
| Binding fields | `index`, `length`, `offset`, `buffer_id`, `alloc_length`, `gpu_address`, optional `heap_{id,offset,size,type}`, `blob` (`{id, start, len}`), `data`/`data_before` (v1 base64), `data_valid`, `snap` (`"gpu"`), `resident` (`use`/`useResource`/`bound`/`heap`/`set`/`texture`/`indirect_range`/`alias`/`none`), `extent`/`extent_src`, `attribute_stride`, `logical_length` |

### Snapshot validity

`data_valid: true` is set only when no incomplete CB writes aliasing memory, no earlier queue CB
is enqueued-uncommitted, no encoded event wait is unsatisfied, no IO CB loads into the buffer, and
no incomplete CB holds an opaque encoder. At `commit`, the recorder re-hashes valid shared (and,
unless `MTLREC_SNAPSHOT_PRIVATE=0`, private) snapshots and emits `invalid` meta lines on mutation.
The reader trusts `data_valid` in `snapshot-validity` images except bindings with an `invalid`
line (or uncommitted CBs when `commit_recheck: true` lacks `cb-checked`). Format `<= 1.1` or
lines with `fmt` and no `start` line are inexact. `snap: "gpu"` without `invalid` takes exact
bytes from `REC.gpu.jsonl` (missing or unordered lines are inexact). Inexact inputs cap dependent
findings at `SUSPECT`.

### Meta, events, GPU lines, and blob store

- Meta (`REC.meta.jsonl`). `start` (`format: "airlean-recording"`, `format_version: "2.5"`,
  `requires`, `env`, counts, optional `commit_recheck`/`blobs_path`), `exit`/`crashed` (async-safe
  crash signal produces a `"crashed"` recording gap in `Recording.gaps`, and `MTLREC_CENSUS=1` is
  optional), `exec`/`exec-failed`, `library` (path/size/mtime_ns/sha256), `invalid`, `cb-checked`,
  `table-changed`, `mark`, `extent`, `build-failed`, `ml_dispatch`, `program-exit`, and `note`.
- Events (`REC.events.jsonl`). `buffer`, `cb`/`enc`/`end`/`enqueue`/`commit`/`complete`,
  `dispatch`, `barrier`/`q_barrier`/`fence_update`/`fence_wait`/`signal`/`wait`/`q_signal`/
  `q_wait`, `blit`/`indirect_read`/`sparse_map`, `mtl4`/`ml_dispatch`/`opaque_pass`, `wait_enter`/
  `present`/`host_wait`/`host_event`/`host_signal`, `argbuf_slot`/`purgeable`/`release`/
  `buffer_free`/`aliasable`/`allocator_reset`/`concurrent`. Guard mode (`MTLREC_GUARD=1`) maps
  CPU-visible pages `PROT_NONE` between `commit` and completion/wait.
- GPU lines (`REC.gpu.jsonl`). `{seq, buffer, start, len, blob, status, unordered, pid, epoch}`
  written on completion (`status == 4` or Metal 4 post-commit event) by an injected pre-dispatch
  copy kernel (staging capped by `MTLREC_GPU_INFLIGHT`). Unordered bindings start invalid in
  `Recording.overlay` and remain invalid in the pipeline (`Cert.lean` does not narrow unordered GPU
  copies yet), while `HazardBind.untaint` is exposed as a standalone `hazardcheck` (`"untaint"`) RPC
  helper.
- Blob store (`REC.blobs`). 28-byte record header (`0-15` first 16 bytes of
  `SHA-256(kind || content)`, `16-19` content len LE, `20-23` stored len LE, `24` kind `0` raw /
  `1` chunk manifest, `25` codec, `26-27` zero). The codecs are `0` raw, `1` zlib, `2` `shuffle4+zlib`,
  `3` lz4 raw block, `4` `shuffle2+zlib`, and `5` `uniform-fill`. v2.5 splits on 64 KiB boundaries from
  buffer byte `0` (`aligned-chunks`).

### Versions and fail-closed reader policy

| Version | Added |
|---|---|
| `0` / `1.0` / `1.1` | Legacy unversioned (`0`). `format_version`, `requires`, `fmt`, `write-failed`, non-finite FC strings (`1.0`). `pid`/`epoch`, `icb` barrier, `library`, `enqueue` (`1.1`) |
| `1.2` / `1.3` | `requires: ["snapshot-validity"]`, `invalid`, `exec*`, `unrecorded-child`, `late-load`, `host_signal`, `env`, `skipped` (`1.2`). `REC.gpu.jsonl`, `snap: "gpu"` (`1.3`) |
| `2.0` / `2.1` | `requires: [..., "blob-store"]`, `REC.blobs`, `fmt: 2`, `release`, `concurrent`, `census`, `unwaited`, `late-residency`, `resident`, `caller_image`, linked functions, textures, `indirect_args`, `mtl4` (`2.0`). `function_tables`, `preloaded_libraries`, dynamic `libraries`, `table-changed` (`2.1`) |
| `2.2` / `2.3` | `icb_call` and GPU copies of ICB bindings (`2.2`). `requires: [..., "icb-range"]`, `icb_range_pending`, `icb_pending`, GPU ICB range copies, 24 B Metal 4 indirect args (`2.3`) |
| `2.4` / `2.5` | `requires: [..., "mtl4-order"]`, Metal 4 ordering events (`2.4`). `requires: [..., "aligned-chunks"]`, 64 KiB buffer-aligned blob chunks (`2.5`) |

Under the fail-closed reader policy, unknown major versions, unknown `requires` entries, malformed
JSON, missing required fields, or a `library` whose size/SHA-256 changed since recording exit `4`
(a torn last line is dropped with a warning). Recording gaps (`torn-record`, `missing-start`,
`write-failed`, `icb-range-unknown`, `icb-unseen-commands`, `missing-dispatches`,
`late-dispatches`, `crashed`, `missing-exit`, `missing-events`, `late-load`, and
`unrecorded-feature` in `Recording.gaps`, plus `validateJsonl` sequence holes) mark `inter_dispatch`
as `incomplete` in `Pipeline.lean` when events are present (exiting `3` under `--strict-complete`),
and no ordering verdict crosses an event gap ([usage.md](usage.md#exit-codes)).

### Validation

`airlean rec validate` (`Rec/ValidateDefs.lean` runtime, `Rec/Validate.lean` proofs, via
`Cmd/RecCmd.lean` called in-process by `airlean-bin cli` or over JSON-RPC by `airlean-bin reccmd`)
validates untrusted recordings and exits `3` on `validateJsonl` gaps (`seq` holes or truncated
trailing lines). It checks field types, strict base64, allocation bounds, syntactic blob references
(32-hex `id` and offset/length bounds, while `REC.blobs` presence and contents are checked later by
`Rec/Blobs.lean` during recording reads), size budgets, grid bounds (`< 2^64`), and key uniqueness
(`(pid, epoch, seq)` and, for `epoch != 0`, `(pid, epoch, n)`).
