# Architecture

AIRLean analyzes Apple Metal GPU workloads (MLX, PyTorch MPS, llama.cpp/ggml, tinygrad, candle,
standalone `.metal`/`.metallib`, graphics/mesh, raytracing, IOSurface video, WebGPU/Naga/Tint,
Metal 4, and bindless pipelines) by recording real launches from unmodified programs and replaying
them on the GPU and in a compiled Lean 4 AIR evaluator. Its design rule is zero false positives at
strong tiers: every `CONFIRMED` or `DEFINITE` finding is decided by a compiled Lean 4 binary
against explicit proofs, hardware profiles, and trust-base assumptions.

- [Goals, non-goals, and design decisions](#goals-non-goals-and-design-decisions)
- [Lean-native core and Python boundary](#lean-native-core-and-python-boundary)
- [Data flow and module map](#data-flow-and-module-map)
- [Stage B semantics and limits](#stage-b-semantics-and-limits)
- [Trust base, validation, and open risks](#trust-base-validation-and-open-risks)
- [Recording format (v2.5)](#recording-format-v25)

![AIRLean architecture pipeline](assets/pipeline.svg)

## Goals, non-goals, and design decisions

Goals: catch real defects across Metal compute, graphics/mesh, raytracing, Metal 4, and translated
AIR ([bugs.md](bugs.md)); analyze shipped binaries without modifying target programs; emit zero
false positives at `CONFIRMED`/`DEFINITE` tiers ([analyses.md](analyses.md)); and validate
detection by reproducing upstream-fixed bugs on pre-fix code with clean fixed twins.

Non-goals: bit-exact texture filtering (`sample`/`gather`), Stage B evaluation of custom
raytracing user payload pointers, Metal 4 render-encoder replay, tile shaders, verifying kernel
generators rather than emitted launches, and proving Apple's AIR-to-GPU backend correct (checked
differentially via Stage D and compiler triangulation).

| Decision | Rationale |
|---|---|
| Record real launches instead of hand-writing specs | Many bugs live in host launch parameters; invented launch sizes produce false races ([bugs.md](bugs.md) section C). |
| Analyze shipped AIR from the recorded `.metallib` or captured source | Recompiling upstream library source does not guarantee identical bitcode. |
| Use GPU replay (Stage A) as both detector and input reconstructor | Metal Shader Validation catches GPU-side OOB; chained replay recovers inputs snapshots missed for Stage B. |
| Report `poison`/`undef` at observable uses with taint tiers | LLVM legally hoists `nsw` arithmetic and leaves `undef` lanes; strict creation-time trapping rejects valid kernels. |
| Bit-exact float math in Stage B; accuracy in differential fuzzing | Stage B needs concrete values for addresses and branches; numerical tolerances belong at the API level. |
| Lean is the sole decider of `CONFIRMED` and `DEFINITE` | Rules kept in two languages drift. Unchecked findings stay `SUSPECT`; missing or stale binaries exit 4. |

## Lean-native core and Python boundary

All CLI parsing, recording reading, AIR compilation/disassembly orchestration, Stage B/C
evaluation, Stage A/D Metal host coordination, inter-dispatch hazard analysis, Wave 1-9 checks,
reporting, caching, and verdict decisions live in compiled Lean 4 (`546` `.lean` files / `187,142`
lines total; `504` files / `172,940` lines under `lean/AIRLean/`). Python (`airlean/`, `11` `.py`
files / `3,391` lines, zero third-party runtime dependencies) is restricted to the frozen CLI/SDK
launcher, `pytest --airlean` plugin, `interpose.m` recorder launcher, and `pyhook/` tensor-extent
hooks.

`lean/lakefile.toml` builds two multicall Lean binaries:

- `airlean-bin` (`defaultTargets`, `321` reachable `.lean` files / `96,562` lines, bundled
  stripped in the `macosx_15_0_arm64` wheel): dispatches 22 subcommands (`cli`, `nativecli`,
  `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`, `symbcheck`,
  `fuzzcheck`, `overflowcheck`, `airlean-check`, `monitorcheck`, `leaneval`, `proveCheck`,
  `metallibparse`, `wavecheck` with 57 persistent JSON-RPC ops, and 6 Core Engine subcommands
  `reportcmd`/`enginecmd`/`reccmd`/`hazardextcmd`/`explainperfcmd`/`utilcmd` hosting 61 ops).
  Eight subcommands emit verdict seals (`AIRLEAN_SEAL_LOG`, `Verdict/Seal.lean`) verified before
  any strong finding is returned.
- `airlean-test`: dispatches 13 test/generator subcommands, including `native-suite` (`37`
  compiled suites in `lean/CmdTest/`, built with `-O0`, ~0.2 s CPU).

Shared IR infrastructure and strict runtime/proof separation:

- `AIRLean/JsonUtil.lean` + `Cmd/JsonRpc.lean` share JSON codecs and persistent batch IPC.
- `AIRLean/IR/LowerDefs.lean` + `IR/Lower.lean` provide canonical Core AIR lowering and
  equivalence proofs.
- `AIRLean/IR/EvalDomainDefs.lean` + `IR/EvalDomain.lean` share vector, aggregate, GEP, integer,
  and CFG domain lifting across evaluators.
- `AIRLean/IR/CoreExecDefs.lean` + `IR/CoreExec.lean` provide the policy-parameterized BV
  execution core shared by `Symb/SymEval.lean` and `Prove/Exec.lean`.
- Runtime `*Defs`/`*Core`/`*Keys` modules keep proof-only modules out of `AirleanBin`'s
  transitive closure. All Metal/OS FFI stays outside Lean's TCB in standalone Objective-C
  `lean/ffi/metal_host.m` (`--info`, `--run`, `--record`), called over `IO.Process` JSON.

## Data flow and module map

`airlean check PROGRAM` records then analyzes; `airlean analyze REC` analyzes a recording. Both
invoke `airlean-bin cli` (`AIRLean/Native/CliArgs.lean` -> `Pipeline.lean`, `Cmd/NativeChecks.lean`).

```text
program (MLX, PyTorch, C++, Swift, Rust, ...)
  |  DYLD_INSERT_LIBRARIES
  v
recorder: airlean/interpose.m (airlean/recorder.py or metal_host.m --record)
  |  <rec>.jsonl          dispatch lines (kernel, origin, grid, bindings, setBytes, FCs)
  |  <rec>.meta.jsonl     process lifecycle, library manifest, invalidations, marks, extents
  |  <rec>.events.jsonl   ordering trace (CBs, encoders, barriers, fences, events, blits)
  |  <rec>.gpu.jsonl      GPU-side snapshots, indirect args, ICB range snapshots
  |  <rec>.blobs          content-addressed binary blob store (codecs 0-5, 64 KiB aligned chunks)
  |  <rec>.after.jsonl    optional post-execution output buffers (MTLREC_AFTER=1)
  |  libs/                captured runtime MSL sources and copied .metallib files
  v
lean/AIRLean/Native/RecReader.lean & lean/AIRLean/Rec/  -->  Dispatch / Recording model
  v
lean/AIRLean/Native/Pipeline.lean & Cmd/NativeChecks.lean (per selected launch):
  +-> Stage A: Metal GPU replay (Native/MetalHost.lean -> lean/ffi/metal_host.m)
  |     shader validation OOB/stack/alignment, offscreen render, accel-struct replay,
  |     chained CB/blit/ICB input reconstruction, nondeterminism, Apple sentinel guards
  +-> Stage B: Lean 4 AIR evaluator (Native/MetalToolchain.lean + leaneval / monitorcheck)
  |     shipped AIR extraction, launch/float-CAS lints, sampled TG execution with taint
  |     monitor, multi-fill re-runs; unsupported launches counted in coverage
  +-> Stage C (optional --symbolic): leaneval --symb checks all threads via CaDiCaL LRAT
  +-> Benign-race filter, optional --triage, witness replay (airlean-check), Apple cap,
  |     tier guards (Verdict/Guards.lean), coverage accounting (coveragecheck)
  v
Inter-dispatch & Metal API (hazardcheck, hazardextcmd, apicheck on .events.jsonl)
  v
Late stages: Stage D diffexec (metal_host.m vs leaneval), --precision (nancheck),
  --live-validation, build failures, kernel identity, hwGate (HwProfiles.lean), preview gate
  v
verdictcheck (tier guards, AIRLEAN_SEAL_LOG verification, owner/known-bug labels)
  + reportcmd (text, JSON, SARIF, JUnit, Markdown, HTML, GitHub, Xcode, suppressions)
```

| Layer | Paths | Role |
|---|---|---|
| Python boundary (`11` `.py` files, `3,391` lines) | `airlean/{__init__,__main__,analyze,client,errors,lean,pytest_plugin,recorder}.py`, `airlean/pyhook/{sitecustomize,_airlean_mlx_kernels,_airlean_torch_extents}.py`, `airlean/interpose.m` | Frozen CLI/SDK entrypoints, POSIX shim & SHA-256 stamp checker, `pytest --airlean`, Objective-C interposer, and self-contained PyTorch/MLX extent hooks. |
| Lean native core (`504` files under `lean/AIRLean/`, `546` total) | `AIRLean/{Native,IR,Sem,Check,Model,Taint,Verdict,Hazard,Api,Symb,Overflow,Prove,Nan,Fuzz,Rec,Coverage,Bounds,Access,Engine,Report}/`, `Cmd/`, `CmdTest/` | Full pipeline, shared IR lowering/domains/BV core, Stage B/C/prove/fuzz/overflow/hazard/API/Wave 1-9 checkers, `airlean-bin` (`22` subcommands), `airlean-test` (`13` subcommands, `37` suites). |
| Metal host & profiles | `lean/ffi/metal_host.m`, `lean/profiles/*.json` | Standalone Objective-C GPU host (outside Lean's TCB) and 8 declarative Apple Silicon hardware profiles synced into `Verdict/HwProfiles.lean`. |
| Tests & scripts | `tests/{conftest,test_airlean}.py`, `tests/api-v1.json`, `tests/fixtures/regress/`, `scripts/{preflight.sh,audit.py,lean_verify.py,release.py,sync_hw_profiles.py,tsan_stress.m}` | `32` fast tests + `1` slow audit test (`0` skipped), frozen v1 API contracts, preflight/audit/crosscheck/mutant/release/profile tooling. |

## Stage B semantics and limits

The Stage B finder (`Sem/Finder.lean`, `leaneval`) and witness replay (`Check/Replay.lean`,
`airlean-check`) implement the same AIR semantics:

| Aspect | Semantics |
|---|---|
| Values | Fixed-width `BitVec` integers; bit-exact IEEE floats plus macOS 27 packed FP8 (`E4M3`/`E5M2`), FP4 (`E2M1`), and `UE8M0` scales (`Sem/PackedFloat.lean`). `air.compile.denorms_disable` flushes fp32 subnormals to zero. `Sem/SpecUlp.lean` encloses single-precision transcendentals in sound ULP intervals for ordered comparisons while straddling branches stay `SUSPECT`; GPU tables (`--math`, `--rcp`) refine exact values. |
| Memory & extents | Per-byte initialization state; pointers are `(alloc, offset, addrspace)`. Device buffers span the whole `MTLBuffer` so negative-stride views stay valid; bytes outside `BufferBinding.extent` read as stale (`oob-tensor` on observable use). Buffers `>= 256 MiB` are paged sparsely. |
| Stored GPU pointers | Host-written device addresses in buffers, `setBytes`, or depth-2/3 resources (`pointer_fixups`, `resources`) resolve to target allocations; unresolvable addresses yield `SUSPECT` `unresolved-pointer`. |
| Taint & multi-fill | Generated bytes, derived values, and writes under tainted branches or addresses are tainted (allocation-wide or all-writable fallback capped at 256 MiB). Any launch reading generated bytes with a `DEFINITE` finding re-runs with three alternate fills (all-zero, all-one, max positive per element type) up to the witness TG; the finding stays `DEFINITE` only if every re-run confirms it. |
| Poison & undef | Reported at observable uses (address, branch, divisor; overflowed stored data stays `SUSPECT`), not creation. |
| Scheduling & atomics | Threads execute to barriers, `simdgroup_barrier`, SIMD collectives, or exit. Per-interval access sets decide races (including intra-TG texture races); `Check/SyncRace.lean` certifies races beside fences and ordered atomics across all valid `rf`. Spin-waits polling unchanged locations yield; an earlier TG waiting on a later TG reports `SUSPECT` `occupancy-hang`. |
| Graphics & raytracing | `Sem/Render.lean` models vertex/fragment/mesh/object entry points with exact built-ins and non-exact interpolated inputs; `Sem/Raytracing.lean` models standard intersections conservatively as `Lvl.apx`. |
| Threadgroup sampling | Grids `<= 64` TGs run whole. Larger grids run corners, up to 24 shape TGs (crossing `2^31`, `2^32`, `2^16`, `2^15`, `2^24`, penultimate/midpoint, power-of-two edges), 4 seeded random TGs, plus extra random TGs within `0.5x` base time (max `5 s`, max `64` extra, hard cap `4,096` TGs). Cross-TG races are checked among executed TGs. |
| Not supported ("not analysed") | Texture formats outside [apple-gpu.md](apple-gpu.md#8-textures), Metal 4 tensor ops other than `matmul2d`/`convolution2d`, Apple `/System/` code without `--apple-air`, unordered/missing GPU indirect-arg or ICB-range snapshots, unrecorded function pointers/dynamic libraries/linked functions, custom raytracing IFTs or user payload pointers, and `MTL4RenderCommandEncoder`. |

## Trust base, validation, and open risks

| ID | Assumption | Support |
|---|---|---|
| A-PARSE | Lean's parser reads `.ll` faithfully | `IR/ParseProof.lean` (lexer/CanonTy/WF proofs) + `airlean-test native-suite` & `airparse` |
| A-AIR / A-MODEL | `air.*` semantics and Lean models match hardware | Stage D differential tests, MSL spec, [apple-gpu.md](apple-gpu.md), `lean_verify.py crosscheck` (`28` cases) |
| A-MEM | Race-free kernels run sequentially consistently | MSL 6.10.1 (no published formal Metal memory model) |
| A-FP | Safe-mode float arithmetic is correctly rounded | IEEE 754, GPU differential tests |
| A-SAME | Analyzed AIR is the AIR that ran | Shipped `.metallib` SHA-256 manifest + bitcode hash (`Rec/Metallib.lean`); changed library exits 4 |
| A-LEAN / A-LEANC | Lean kernel, 3 standard axioms, compiler & runtime are sound | `AxiomAudit.lean` (`2,113` theorems, `106,409` constants), `StatementsAudit.lean` (`77` headlines), `leanchecker` |
| A-JSON / A-STALE | Host-to-Lean wire JSON and binary freshness match | Lean native reader (`Rec/`), `tests/test_airlean.py`, SHA-256 `.airlean` bundle stamps |
| A-BACK | Apple's AIR-to-GPU backend preserves semantics | Differential testing only (Stage D, compiler triangulation, [apple-gpu.md](apple-gpu.md) 4.11) |

Validation relies on `airlean-test native-suite` (`37` suites), `tests/test_airlean.py` (`32` fast
+ `1` slow test), buggy/fixed regression pairs, GPU canaries (`airlean doctor --probes`, `airlean
selftest`), `AIRLEAN_SEAL_LOG` verification, `scripts/audit.py --forbidden`, `AxiomAudit.lean`,
`StatementsAudit.lean`, `lean_verify.py crosscheck` (`28` cases), and `lean_verify.py mutants`
(`67` mutants). Open risks: coverage is per recorded launch (other shapes need fuzzing or symbolic
sizes), AIR is undocumented and shifts across macOS releases, `A-MEM` cannot be formally
discharged without an Apple memory model, and TG sampling bounds very large grids.

---

## Recording format (v2.5)

`airlean/interpose.m` writes format 2.5 recordings; compiled Lean 4 (`Native/RecReader.lean`,
`Rec/`, `Hazard/`) is the sole native reader. Machine-readable JSONL line schemas live in
[schema/recording-v2.json](schema/recording-v2.json). Binary `REC.blobs` layout (including format
2.5 `aligned-chunks`) and full field semantics are specified below.

### Files and process images

For recording `REC` (UTF-8 JSONL except `REC.blobs`; files mode `0600`, `libs/` and folder `0700`;
multi-process appends serialized under file lock; failed writes truncated and logged via
`write-failed`):

| File | Written | Contents |
|---|---|---|
| `REC` | always | One [dispatch line](#dispatch-lines) per launch |
| `REC.meta.jsonl` | always | [Meta lines](#meta-lines): lifecycle, notes, library manifest, invalidations, marks, extents |
| `REC.events.jsonl` | unless `MTLREC_EVENTS=0` | [Events lines](#events-lines): host calls ordering GPU work |
| `REC.gpu.jsonl` | with snapshots unless `MTLREC_GPU_SNAPSHOT=0` | [GPU lines](#gpu-lines-blob-store-and-after-lines): GPU-copied bindings, indirect args, ICB ranges |
| `REC.blobs` | with snapshots or `MTLREC_AFTER=1` | Content-addressed compressed binary blob store |
| `REC.after.jsonl` | with `MTLREC_AFTER=1` | Post-completion buffer snapshots |
| `libs/` | when loading in-memory metallib | `<first 12 bytes of sha256, hex>.metallib`, shared across recordings in folder |

Every line carries `pid` and `epoch` (`CLOCK_MONOTONIC_RAW` ns at recorder init; fresh on `exec`
and `fork`). `(pid, epoch)` identifies a process image; `seq` (dispatches) and `n` (events) count
from 0 per image without gaps; dispatches are keyed by `(pid, epoch, seq)`. The Lean reader streams
dispatches and lazy-loads blobs (keeping `<= 64 MiB` resident).

Out-of-process GPU work: `DYLD_INSERT_LIBRARIES` tracks direct `fork`/`exec`/`posix_spawn`
children (`unrecorded-child` logs SIP/hardened/excluded children; `/System/Library/.../MTLCompilerService`
is allow-listed `gpu-free`). Out-of-process XPC or `launchd` GPU helpers are not intercepted.

### Dispatch lines

Core fields map to `Dispatch` (`fmt` dropped on read; unknown keys preserved in `extra`):

| Field | Type | Meaning |
|---|---|---|
| `fmt`, `seq`, `command_buffer`, `pid`, `epoch` | int | Writer major version (`2`), per-image dispatch counter, CB id, process image |
| `kernel`, `library_kind`, `library_path` | string / enum / string? | `MTLFunction` name, `metallib`/`source`/`unknown`, metallib path or `libs/` path |
| `source`, `source_blob`, `compile_options`, `function_constants` | string?, blob?, obj, obj | Runtime MSL source (in blob if `>= 1,024` UTF-16 units), `MTLCompileOptions` (+ dynamic `libraries`), FC map `idx -> {type, value, raw}` (`"inf"`, `"-inf"`, `"nan"` for non-finite) |
| `dispatch_kind`, `grid`, `threads_per_threadgroup` | enum, 3 ints, 3 ints | `threads`/`threadgroups`/`indirect`/`icb_exec`/`render`; `indirect` rewrites on GPU resolution (else unanalysed) |
| `indirect_args`, `icb_range_pending` | obj?, obj? | `{buffer, offset[, len]}` (12 B, or 24 B Metal 4 `dispatchThreadsWithIndirectBuffer:`); `{call, cmd}` (v2.3 GPU-written ICB range candidate) |
| `threadgroup_memory`, `buffers`, `bytes_args`, `nil_buffers` | obj, list, list, list? | TG memory map, `setBuffer` [bindings](#bindings), `setBytes` `{index, data[, attribute_stride]}`, `setBuffer:nil` indices |
| `resources`, `pointer_fixups`, `private_unscanned_{buffers,resources}` | lists | `useResource` bindings (`index: -1`), depth-3 BFS GPU-address fixups `{in, index/buffer, offset, target, target_offset[, aliases]}`, unscannable `MTLStorageModePrivate` buffers/resources (`>= 8 B`) |
| `origin` | string | `rec:pid=N` + words: `mtl4`, `render(...)`, `indirect(...)`, `icb(HOW cmd=N call=K)`, `linked-functions`, and `*(unsupported)` tokens (Stage A/B still handle supported `textures-bound`, `raytracing`, and complete `function-table`) |
| `textures`, `samplers` | list?, list? | Bound textures (`index`, `type`, `pixel_format`, `width`, `height`, `depth`, `mipmap_levels`, `array_length`, `storage`, `usage`, optional `uid`/`tex_id`/`sample_count`/`sparse`/`swizzle`/view/IOSurface plane/backing-buffer fields; dedupe hashes `index` + 9 layout keys) and sampler indices |
| `caller_image`, `loader_image` | string? | `/System/` creator image (Apple code) and non-`/System/` `newLibraryWithData:` loader image |
| `linked_blob`, `linked_functions`, `linked_groups`, `linked_libraries`, `preloaded_libraries`, `function_tables`, `binary_archives` | various? | `MTLLinkedFunctions` (including stitched graphs and MPS DAG libraries), dynamic libraries (`{install_name, ...}`), visible function tables `{index, size, entries}`, binary archive count |
| `pipeline_options`, `pipeline_stats`, `acceleration_structures`, `rt_has_ift` | obj/list/bool? | Descriptor flags (`maxTotalThreadsPerThreadgroup`, `threadGroupSizeIsMultipleOfThreadExecutionWidth`, `supportIndirectCommandBuffers`, `maxCallStackDepth`), `MTLComputePipelineState` metrics, RT accel bindings and IFT flag |
| `icb_exec`, `icb_fixups`, `pso_fixups`, `icb_pipelines`, `icb_resources`, `stage`, `render`, `skipped` | various? | GPU-written ICB replay metadata, Metal 3 render draw metadata (`stage: "render"`, no compute `dispatch` event), and snapshot skip reason (`dedupe`/`budget`) |

An `MTLDynamicLibrary` entry (in `compile_options.libraries` and `preloaded_libraries`) carries
`install_name` plus its origin: library fields (`library_kind`, `library_path`, `source` /
`source_blob`, `compile_options`) for `newDynamicLibrary:error:`, `library_kind: "metallib"` with
`library_origin: "newDynamicLibraryWithURL"` for serialized dynamic libraries, or `unknown: true`.

#### Bindings

| Field | Meaning |
|---|---|
| `index`, `length`, `offset`, `buffer_id`, `alloc_length`, `gpu_address` | `[[buffer(index)]]` (`-1` for resources), `MTLBuffer.length - offset`, `setBuffer` offset, hex object id, full `MTLBuffer.length`, `gpuAddress + offset` |
| `heap_id`, `heap_offset`, `heap_size`, `heap_type` | Optional `MTLHeap` UID, offset, size, `"placement"` / `"automatic"` |
| `blob`, `data`, `data_before`, `data_valid`, `snap` | Blob `{id, start, len}` (`start = 0` if whole buffer fits cap else `offset`), v1 inline base64 fallback, encode-time validity bool, optional `snap: "gpu"` (bytes in `REC.gpu.jsonl`) |
| `resident`, `extent`, `extent_src`, `attribute_stride`, `logical_length` | Resource residency provenance (`use`/`useResource`/`bound`/`heap`/`set`/`texture`/`indirect_range`/`alias`/`none`), `[start, end)` tensor extent (`torch-input`/`torch-output`/`kernel-arg`/`annotation`), `attributeStride`, test-only logical length |

#### Snapshot validity

A snapshot is marked `data_valid: true` only when no incomplete CB binds/writes aliasing memory,
no earlier queue CB is enqueued-uncommitted, no encoded event wait is unsatisfied, no IO CB loads
into it, and no incomplete CB holds an unrecorded/opaque encoder. At `commit`, the recorder
re-hashes valid shared (and, unless `MTLREC_SNAPSHOT_PRIVATE=0`, private) snapshots and checks
earlier-running CBs; mutations emit meta `invalid` lines.

Reader per-binding decision:
- Image requires `snapshot-validity`: trust `data_valid`, except bindings named by an `invalid`
  line for that `seq` (or in uncommitted CBs when `commit_recheck: true` without `cb-checked`),
  which become inexact.
- Format `<= 1.1` (no `snapshot-validity`), or dispatch line with `fmt` and no meta `start`: all
  inexact. Format `0` / synthetic lines without `fmt` and `start`: as written.
- `snap: "gpu"` in a `snapshot-validity` image with no `invalid` line: takes bytes from
  `REC.gpu.jsonl` as exact (or window if truncated); missing/unordered GPU line stays inexact.
  Inexact inputs cap dependent findings at `SUSPECT`.

### Meta lines

Each line carries `phase`, `pid`, `epoch`:

| `phase` | Fields & meaning |
|---|---|
| `start` | `format: "airlean-recording"`, `format_version: "2.5"`, `requires: ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"]`, `classes`, `counts`, `unsupported`, `dispatches`, `command_buffers`, optional `commit_recheck`, `blobs_path`, `env` (`executable`, `python`, `macos`, `macos_build`, `gpu`, `gpu_family`, `metal`) |
| `exit` / `crashed` | `exit`: counts/classes/unsupported/dispatches/CBs (waits `<= 2 s` for handlers; optional `census` under `MTLREC_CENSUS=1`, arm64 only; minimal `signal: "SIGTERM"` form if idle). `crashed`: async-signal-safe `signal` (`SIGABRT`/`SIGSEGV`/`SIGBUS`), `dispatches`, `command_buffers`, `active_cbs` (`coverage.crashed: true`) |
| `exec` / `exec-failed` | Image handoff (`path`, `dispatches`) or failed `exec` continuation |
| `library`, `invalid`, `cb-checked`, `table-changed` | Metallib manifest (`path`, `size`, `mtime_ns`, `sha256`); commit invalidation (`seq`, `buffer`/`*indirect*`/`*icb*`, `why`); post-recheck CB seal (`cb`); VFT mutation before CB completion (`seq`, `table`) |
| `mark`, `extent`, `build-failed`, `ml_dispatch`, `program-exit` | User/hook marks (`label`, `seq`), PyTorch output extents (`buffer`, `nbytes`, `seq_lo`, `seq_hi`), `nil` library/function/PSO failure, Metal 4 ML dispatch, non-zero process exit (`returncode`, `stderr_tail`) |
| `note` | `what`: `write-failed` (file + `seq`/`n`/`bytes`/`why`), `unrecorded-child` (`path`, `why`: `protected`/`hardened`/`environment`/`excluded`, optional `cmd`/`cmd_len`), `late-load`, `api-validation`, `unwaited`, `late-residency`, `rotated`, `rotate-failed`, `guard-unprotect-failed` |

`airlean/pyhook/` writes structured `mark` labels: `airlean:args ` (`mx.fast.metal_kernel` sizes;
disabled on lazy trace/import ambiguity), `airlean:kernel ` (inline MSL source `<= 256 KiB` or
sha256 summary + Python file), `airlean:at ` (dispatch `[lo, hi)` -> `FILE:LINE` / op / module),
`airlean:lib ` (`torch` version + dispatch-mode bool), plus `airlean:view `, `airlean:kcall `, and
`airlean:opdiff `. `mtlrec_rotate` ends an image with a `rotated` note and starts a fresh epoch in
the next segment.

### Events lines

Each line carries `ev`, `pid`, `epoch`, `n` (monotonic API order under lock). Buffers are
`[buffer_id, uid]` pairs:

| `ev` | Fields & API |
|---|---|
| `buffer` | `buf`, `uid`, `len`, `storage`, `heap`, `hazard` (`tracked`/`untracked`), `hazard_raw`, `gpu_addr`, optional `heap_uid`/`heap_type`/`heap_offset`/`aliasable` (or `tex: true` / `icb: true`) |
| `cb`, `enc`, `end`, `enqueue`, `commit`, `complete` | CB creation (`cb`, `q`, `unretained`, optional `mtl4`, `allocator`, `io`); encoder (`enc`, `cb`, `kind`: `compute`/`blit`/`ml`, `concurrent`, `mtl4`); `endEncoding`; `enqueue`; `commit` (+ `q` for Metal 4); completion (`cb`, `status`, error fields, optional `encoder_info`) |
| `dispatch` | `seq`, `enc`, `cb`, `bufs`, `pso` (`max_threads`, `exec_width`, `static_tg`), optional `icb_exec`, `icb_call` (v2.2: commands in one ICB call run concurrently without `setBarrier`), `icb_pending` (v2.3) |
| `barrier`, `q_barrier`, `fence_update`, `fence_wait`, `signal`, `wait`, `q_signal`, `q_wait` | Metal 3 `memoryBarrier*`/`setBarrier` and Metal 4 `barrierAfterEncoderStages:` (`after`, `before`, `vis`), queue barriers (`consumer`/`producer`), fences (+ `stages`), CB/queue events |
| `blit`, `indirect_read`, `sparse_map` | Buffer/ICB/texture/mipmap blits (`op`, `src`/`dst`, `io`), indirect arg / ICB range reads, sparse tile mapping updates/copies |
| `mtl4`, `ml_dispatch`, `opaque_pass` | Metal 4 queue creation (`q`; pure Metal 4 compute pairs in measured relations without `vis = 0` barriers can reach `DEFINITE`; mixed Metal 3/4, blits/ICBs, `vis = 0` stay `SUSPECT`), Metal 4 ML dispatch, unrecorded opaque encoder (`render`/`parallel_render`/`accel`/`resource_state`/`ml`/`io_texture`) |
| `wait_enter`, `present`, `host_wait`, `host_event`, `host_signal` | Blocking wait entry (`tid`, `kind`, `enqueued`, `committed`), `presentDrawable:` epoch, host completion/event observation and `setSignaledValue:` |
| `argbuf_slot`, `purgeable`, `release`, `buffer_free`, `aliasable`, `allocator_reset`, `concurrent` | `MTLArgumentEncoder` slots, `setPurgeableState:` prev/next, free/purge while CBs pending (`pending`), clean dealloc, `makeAliasable`, in-flight `MTL4CommandAllocator` reset, concurrent encoder call |

Guard mode (`MTLREC_GUARD=1`) protects CPU-visible pages (`PROT_NONE`) from `commit` until
completion or host wait; the first CPU fault restores `orig_prot` and logs `host_access` (`uid`,
`off`, `write`, `tid`, `cbs: [[cb, status], ...]`). `guard_efault` (`call`) is a reserved reader
event (exit 3; not emitted by `interpose.m`).

### GPU lines, blob store, and after lines

GPU lines (`REC.gpu.jsonl`) carry `{seq, buffer, start, len, blob, status, unordered, pid, epoch}`
written on CB completion (`status == 4`, or Metal 4 post-commit event). A recorder copy kernel
runs inside the program's compute encoder immediately before the dispatch (followed by a buffer
barrier in concurrent encoders), saving/restoring PSO and buffers 28-30; staging memory is capped
by `MTLREC_GPU_INFLIGHT` (default 1/8 working set, 1-4 GiB). Bindings with non-empty `unordered`
start `data_valid: false` and are untainted up to the first byte an unordered dispatch may write
(`HazardBind.untaint`). Format 2.2/2.3 also GPU-copy direct indirect args (12 B), Metal 4
indirect args (12/24 B), ICB command bindings, and GPU-written ICB ranges (`icb_call`, `count`,
`cmds`, `unseen`, `unordered`; `Recording.icbRan` keeps only ranges from completed, ordered
copies).

Blob store (`REC.blobs`) is an append-only sequence of records with a 28-byte header: bytes `0-15`
record id (first 16 bytes of `SHA-256(kind || content)`), `16-19` content length (`uint32` LE),
`20-23` stored length (`uint32` LE), `24` kind (`0` raw bytes, `1` manifest of chunk ids), `25`
codec (`0` raw, `1` zlib, `2` `shuffle4+zlib` [default level 6], `3` lz4 raw block, `4`
`shuffle2+zlib` [FP16/BF16, default level 6], `5` `uniform-fill` [1-byte constant chunk]), `26-27`
zero. `MTLREC_BLOB_CODEC` (`auto` tries `5`, raw, zlib, and shuffles) and `MTLREC_BLOB_LEVEL`
select the codec. Buffer snapshots split on 64 KiB boundaries relative to byte 0 of the buffer
(v2.5 `aligned-chunks`) so offset windows and successive snapshots deduplicate interior chunks.
`MTLREC_BLOB_FILE` shares one append-only store under `flock` (`airlean rec pack` inlines it and
strips `blobs_path`).

After lines (`REC.after.jsonl`) carry `{seq, index, blob | data, status, pid, epoch}` holding
bytes `[offset, alloc_length)` at CB completion (`null` if private failed CB or over cap).

### Versions

`format_version` is `major.minor`. Features a reader must support sit in `start.requires`; unknown
major versions or `requires` features exit 4. Format 2.x only adds fields and reads all older
versions (v0, 1.x, 2.x).

| Version | Added |
|---|---|
| `0` | Unversioned; no `epoch` (legacy read-only) |
| `1.0` | `format`, `format_version`, `requires`, `fmt`, `write-failed`, string non-finite FCs |
| `1.1` | `pid` and `epoch` on all lines; `icb` barrier, `library`, `enqueue` |
| `1.2` | `requires: ["snapshot-validity"]`; `invalid`, `exec`/`exec-failed`, `unrecorded-child`, `late-load`, `host_signal`, `env`, `skipped` |
| `1.3` | `REC.gpu.jsonl`, `snap: "gpu"` |
| `2.0` | `requires: [..., "blob-store"]`; `REC.blobs`, `fmt: 2`, `release`, `concurrent`, `census`, `unwaited`, `late-residency`, `resident`, `caller_image`, linked functions, textures/samplers, `indirect_args`, `mtl4` |
| `2.1` | `function_tables`, `preloaded_libraries`, dynamic `libraries`, `table-changed` |
| `2.2` | `icb_call` on dispatch events / origin; GPU copies of ICB command bindings |
| `2.3` | `requires: [..., "icb-range"]`; `icb_range_pending`, `icb_pending`, GPU range copies, 24 B Metal 4 indirect args |
| `2.4` | `requires: [..., "mtl4-order"]`; Metal 4 `cb`/`enc`/`commit`/`barrier`/`q_barrier`/`fence_*`/`q_signal`/`q_wait` |
| `2.5` | `requires: [..., "aligned-chunks"]`; 64 KiB chunk alignment relative to buffer byte 0 |

### Reader policy

- Malformed JSON or missing required fields exit 4 naming file and line, except a torn last line
  (dropped with warning). Unknown keys are preserved in `extra`.
- A `library` file whose size or SHA-256 changed since recording exits 4 (missing file is noted).
- Gaps exit 3 with `recording:` lines in coverage: `write-failed`, holes in `seq` or `n`, missing
  `exit`/`exec`/`start` lines, unmatched dispatch/event lines, non-allowlisted `unrecorded-child`
  or `late-load`, and uncommitted CBs without `exit`. No ordering verdict crosses an event gap.

### Validation

`airlean rec validate` (`Rec/Validate.lean`, via `airlean-bin reccmd`) validates external or
untrusted recordings: field types and strict base64; allocation bounds (`offset + length <=
alloc_length`, fixups/extents/after/GPU slices in bounds); blob id and length existence in
`REC.blobs`; budgets (`<= 2^40` bytes, strings `<= 64 KiB`, `mark.label <= 512 KiB`, `source <=
256 MiB`); grid bounds (`< 2^64`, device overflow is `launch-limit`, not corruption); and key
uniqueness (`(pid, epoch, seq)` and `(pid, epoch, n)`). It also reports per-binding snapshot
provenance: `exact`, `window`, `not captured`, `stale when encoded`, `changed before commit`,
`uncommitted command buffer`, `older recorder`, `no start line`, `exact (GPU)`, `window (GPU)`,
`GPU copy missing`, or `GPU copy unordered`.
