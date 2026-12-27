# Architecture

AIRLean analyzes Apple Metal GPU workloads (Swift/C++/Rust/Python apps, standalone `.metal`/`.metallib`,
compute, render/mesh, raytracing, IOSurface video, WebGPU/Naga/Tint, Metal 4, bindless pipelines,
and ML frameworks such as MLX, PyTorch MPS, llama.cpp/ggml, tinygrad, and candle) by recording real
launches from unmodified programs and replaying them on the GPU and in a compiled Lean 4 AIR
evaluator. Every `CONFIRMED` or `DEFINITE` finding is decided by a compiled Lean 4 binary against
machine-checked proofs, hardware profiles, and explicit trust-base assumptions; unproved cases fail
closed to `SUSPECT`.

![AIRLean architecture pipeline](assets/pipeline.svg)

## Goals, non-goals, and design decisions

Goals: detect real bugs across Metal compute, render/mesh, raytracing, Metal 4, and translated AIR
([bugs.md](bugs.md)); analyze shipped binaries without modifying target code; emit zero false
positives at `CONFIRMED`/`DEFINITE` tiers ([analyses.md](analyses.md)); and validate detection on
pre-fix upstream bugs paired with clean fixed twins.

Non-goals: bit-exact texture filtering (`sample`/`gather`), Stage B evaluation of custom
raytracing user payload pointers, Metal 4 render-encoder replay, tile shaders, verifying kernel
generators instead of emitted launches, and proving Apple's AIR-to-GPU backend correct (checked
differentially via Stage D and compiler triangulation).

| Decision | Rationale |
|---|---|
| Record real launches instead of hand-written specs | Many defects live in host launch arguments; synthetic grids produce false races ([bugs.md](bugs.md)). |
| Analyze shipped AIR from `.metallib` or captured source | Recompiling upstream source does not guarantee identical bitcode. |
| Use GPU replay (Stage A) as detector and input reconstructor | Metal Shader Validation catches GPU OOB; chained replay recovers inputs missed by snapshots. |
| Report `poison`/`undef` at observable uses with taint tiers | LLVM legally hoists `nsw` arithmetic and leaves `undef` lanes; creation-time trapping rejects valid code. |
| Bit-exact float math in Stage B; tolerances in differential fuzzing | Stage B needs concrete bits for addresses and branches; ULP budgets belong at the API level. |
| Lean is the sole decider of `CONFIRMED` and `DEFINITE` | Rules split across two languages drift. Unchecked findings stay `SUSPECT`; missing/stale binaries exit `4`. |

## Lean-native core and Python boundary

All CLI parsing, recording reading, AIR compilation/disassembly orchestration, Stage B/C
evaluation, Stage A/D Metal host coordination, inter-dispatch hazard analysis, Wave 1-9 checks,
reporting, caching, and verdict gating live in compiled Lean 4 (`lean/`). Python (`airlean/`) has
zero third-party runtime dependencies and is restricted to the frozen CLI/SDK launcher,
`pytest --airlean`, `interpose.m` launcher, and `pyhook/` tensor-extent hooks.

| Component | Scale | Contents & role |
|---|---|---|
| Lean 4 workspace (`lean/`) | `546` `.lean` files (`187,142` lines); `504` (`172,940` lines) under `lean/AIRLean/` | Pipeline, evaluators, provers, hazard/API/Wave 1-9 checkers, reporting, and proof library ([lean.md](lean.md)). |
| `airlean-bin` (`AirleanBin`) | `321` reachable `.lean` files (`96,562` lines), `22` subcommands | Bundled stripped in the `macosx_15_0_arm64` wheel. Hosts `cli`, `nativecli`, `metallibparse`, 8 verdict-sealing deciders (`verdictcheck`, `airlean-check`, `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`, `leaneval --symb` via `AIRLEAN_SEAL_LOG` / `Verdict/Seal.lean`), `coveragecheck`, `nancheck`, `monitorcheck`, `proveCheck`, `wavecheck` (`57` JSON-RPC ops), and 6 Core Engine subcommands (`reportcmd`, `enginecmd`, `reccmd`, `hazardextcmd`, `explainperfcmd`, `utilcmd`; `61` ops). |
| `airlean-test` (`AirleanTest`) | `13` subcommands, `37` native suites | Standalone test runners plus `native-suite` (`lean/CmdTest/`, built `-O0`, ~0.2 s CPU). Not shipped in wheels. |
| Python boundary (`airlean/`) | `11` `.py` files (`3,391` lines), stdlib-only | Frozen CLI/SDK entrypoints, POSIX shim & SHA-256 stamp checker (`lean.py`), `pytest --airlean`, `interpose.m`, and `pyhook/`. |
| Metal host & profiles | `lean/ffi/metal_host.m`, `8` `lean/profiles/*.json` | Standalone Objective-C GPU host outside Lean's TCB (called over `IO.Process` JSON) and chip profiles synced to `Verdict/HwProfiles.lean`. |
| Tests & scripts | `32` fast + `1` slow pytest tests (`0` skipped), `5` scripts | `tests/{conftest,test_airlean}.py`, `tests/api-v1.json`, `tests/fixtures/regress/`, `scripts/{preflight.sh,audit.py,lean_verify.py,release.py,sync_hw_profiles.py}` + `tsan_stress.m`. |

Shared IR infrastructure and strict runtime/proof separation:

- `AIRLean/JsonUtil.lean` and `Cmd/JsonRpc.lean` share JSON codecs and persistent batch IPC.
- `AIRLean/IR/LowerDefs.lean` and `IR/Lower.lean` implement canonical Core AIR lowering and
  equivalence proofs.
- `AIRLean/IR/EvalDomainDefs.lean` and `IR/EvalDomain.lean` share vector, aggregate, GEP, integer,
  and CFG domain lifting across evaluators.
- `AIRLean/IR/CoreExecDefs.lean` and `IR/CoreExec.lean` provide the policy-parameterized BV
  execution core shared by `Symb/SymEval.lean` and `Prove/Exec.lean`.
- Runtime `*Defs`/`*Core`/`*Keys` modules keep proof-only modules out of `AirleanBin`'s transitive
  closure; all Metal/OS FFI stays outside Lean's TCB in `lean/ffi/metal_host.m`.

## Data flow

`airlean check PROGRAM` records then analyzes; `airlean analyze REC` analyzes an existing
recording. Both run `airlean-bin cli` (`AIRLean/Native/CliArgs.lean` -> `Pipeline.lean`,
`Cmd/NativeChecks.lean`):

```text
program (MLX, PyTorch, C++, Swift, Rust, ...)
  |  DYLD_INSERT_LIBRARIES -> airlean/interpose.m (recorder.py / metal_host.m --record)
  v
REC (.jsonl, .meta.jsonl, .events.jsonl, .gpu.jsonl, .blobs)
  |  AIRLean/Rec/Recording.lean + AIRLean/Rec/Case.lean + FinderCase.lean
  v
Per-launch pipeline (`Pipeline.lean` & `Cmd/NativeChecks.lean`):
  +-> Stage A: Metal GPU compute replay (`MetalHost.runReplay` -> `metal_host.m --replay`)
  |     Metal Shader Validation (`Verdict.StageA`) + optional `--repeats` nondeterminism
  +-> Stage B: Lean 4 AIR evaluator (`LeanEval.run`) + static float-CAS lint (`Verdict.Lint`)
  |     preserves `function_constants`, `threadgroup_memory`, `pointer_fixups`, extents, views
  +-> Stage C (`--symbolic`): `LeanEval.symb` all-threads SAT/LRAT check
  +-> Stage D (`--diffexec`): `LeanEval.dxRun` + `Verdict.StageD` GPU-vs-interpreter diff
  v
Inter-dispatch launch-limit & GPU-error checks (`Hazard/TraceExtract.lean` on `.events.jsonl`)
  v
Fail-closed verdict gating (`Pipeline.gateAndSealFindings`):
  Verdict.Guards (`violation`, preview `gate`, `hwGateWith`, `assumptionGateJson`, `known`)
  + Verdict.Seal (`enforceSeals`, `AIRLEAN_SEAL_LOG`) + Report.Formats (text/JSON/SARIF/JUnit/MD/HTML/Xcode)

Standalone subcommands (invoked explicitly, outside `analyze`/`check`):
  fuzz (standalone Metal kernel + `--target torch|mlx` differential fuzzer -> Lean `Fuzz.answerAll` + `FuzzGate`),
  prove, verify-opt, metallib-audit, hw-litmus, verify-det, webgpu-gate, const-time,
  air-reduce, check-batch-invariant, nan-origin, explain, verify, wavecheck (57 RPC ops)
```

## Stage B semantics and limits

Stage B (`Sem/Finder.lean`, `leaneval`) and witness replay (`Check/Replay.lean`, `airlean-check`)
share one AIR semantics:

| Aspect | Semantics |
|---|---|
| Values | Fixed-width `BitVec` integers; bit-exact IEEE floats plus macOS 27 packed FP8 (`E4M3`/`E5M2`), FP4 (`E2M1`), and `UE8M0` scales (`Sem/PackedFloat.lean`). `air.compile.denorms_disable` flushes fp32 subnormals to zero. `Sem/SpecUlp.lean` encloses fp32 transcendentals in ULP intervals for ordered comparisons while straddling branches stay `SUSPECT`; GPU tables (`--math`, `--rcp`) refine exact values. |
| Memory & extents | Per-byte initialization state; pointers are `(alloc, offset, addrspace)`. Device buffers span the full `MTLBuffer` for negative-stride views; bytes outside `BufferBinding.extent` read stale (`oob-tensor` on observable use). Buffers `>= 256 MiB` page sparsely. |
| Stored GPU pointers | Host-written device addresses in buffers, `setBytes`, or depth-2/3 resources (`pointer_fixups`, `resources`) resolve to target allocations; unresolvable addresses yield `SUSPECT` `unresolved-pointer`. |
| Taint & multi-fill | Generated bytes, derived values, and writes under tainted branches/addresses are tainted (allocation-wide or all-writable fallback capped at 256 MiB). Any `DEFINITE` launch reading generated bytes re-runs with three alternate fills (all-zero, all-one, max positive per element type) up to the witness TG and stays `DEFINITE` only if every re-run confirms it. |
| Poison & undef | Reported at observable uses (address, branch, divisor); data-only overflow stays `SUSPECT`. |
| Scheduling & atomics | Threads run to barriers, `simdgroup_barrier`, SIMD collectives, or exit. Per-interval access sets decide races (including intra-TG texture races); `Check/SyncRace.lean` certifies races beside fences and ordered atomics across all valid `rf`. Spin-waits polling unchanged locations yield; an earlier TG waiting on a later TG reports `SUSPECT` `occupancy-hang`. |
| Graphics & raytracing | `Sem/Render.lean` models vertex/fragment/mesh/object stages (exact built-ins, non-exact interpolated inputs); `Sem/Raytracing.lean` models standard intersections conservatively as `Lvl.apx`. |
| Threadgroup sampling | Grids `<= 64` TGs run whole. Larger grids run corners, up to 24 shape TGs (crossing `2^31`, `2^32`, `2^16`, `2^15`, `2^24`, penultimate/midpoint, power-of-two edges), 4 seeded random TGs, plus extra random TGs within `0.5x` base time (max `5 s`, max `64` extra, hard cap `4,096`). Cross-TG races check executed TGs. |
| Not analysed | Texture formats outside [apple-gpu.md](apple-gpu.md), Metal 4 tensor ops other than `matmul2d`/`convolution2d`, `/System/` code without `--apple-air`, unordered/missing GPU indirect-arg or ICB-range snapshots, unrecorded function pointers/dynamic libraries/linked functions, custom raytracing IFTs or user payload pointers, and `MTL4RenderCommandEncoder`. |

## Trust base, validation, and open risks

| ID | Assumption | Support |
|---|---|---|
| `A-PARSE` | Lean's parser reads `.ll` faithfully | `IR/ParseProof.lean` (lexer/CanonTy/WF) + `native-suite` & `airparse` |
| `A-AIR` / `A-MODEL` | `air.*` semantics and Lean models match hardware | Stage D differential tests, MSL spec, [apple-gpu.md](apple-gpu.md), `lean_verify.py crosscheck` (`28` cases) |
| `A-MEM` | Race-free kernels run sequentially consistently | MSL 6.10.1 (no published Apple formal memory model) |
| `A-FP` | Safe-mode float arithmetic is correctly rounded | IEEE 754, GPU differential tests |
| `A-SAME` | Analyzed AIR is the AIR that ran | Shipped `.metallib` SHA-256 manifest + bitcode hash (`Rec/Metallib.lean`); mismatch exits `4` |
| `A-LEAN` / `A-LEANC` | Lean kernel, 3 standard axioms, compiler & runtime | `AxiomAudit.lean` (`2,113` theorems, `106,409` constants), `StatementsAudit.lean` (`77` headlines), `leanchecker` |
| `A-JSON` / `A-STALE` | Host-to-Lean wire JSON and binary freshness | Native reader (`Rec/`), `tests/test_airlean.py`, SHA-256 `.airlean` bundle stamps |
| `A-BACK` | Apple's AIR-to-GPU backend preserves semantics | Differential testing only (Stage D, compiler triangulation, [apple-gpu.md](apple-gpu.md)) |

Validation combines `airlean-test native-suite` (`37` suites), `tests/test_airlean.py` (`32` fast
+ `1` slow), buggy/fixed pairs, GPU canaries (`airlean doctor --probes`, `airlean selftest`),
`AIRLEAN_SEAL_LOG` verification, `scripts/audit.py --forbidden`, `AxiomAudit.lean`,
`StatementsAudit.lean`, `lean_verify.py crosscheck` (`28` cases), and `lean_verify.py mutants`
(`67` mutants). Open risks: coverage is per recorded launch (other shapes require fuzzing or
symbolic sizes), AIR shifts across macOS releases, `A-MEM` lacks a formal vendor model, and TG
sampling bounds very large grids.

## Recording format (v2.5)

`airlean/interpose.m` writes format `2.5`; compiled Lean 4 (`Native/RecReader.lean`, `Rec/`,
`Hazard/`) is the sole reader. JSONL schemas live in [schema/recording-v2.json](schema/recording-v2.json).
Files are UTF-8 JSONL (except binary `REC.blobs`), mode `0600` (`libs/` and folder `0700`), with
locked multi-process appends (failed writes truncate and log `write-failed`). Every line carries
`pid` and `epoch` (`CLOCK_MONOTONIC_RAW` ns at init; fresh on `exec`/`fork`); `seq` (dispatches)
and `n` (events) count from `0` per `(pid, epoch)` without gaps. The reader streams dispatches and
lazy-loads blobs (`<= 64 MiB` resident). Direct `fork`/`exec`/`posix_spawn` children inherit
`DYLD_INSERT_LIBRARIES` (`unrecorded-child` logs SIP/hardened/excluded children;
`MTLCompilerService` is allowlisted `gpu-free`); out-of-process XPC/`launchd` GPU helpers are not
intercepted.

| File | Written | Contents |
|---|---|---|
| `REC` | always | Dispatch lines keyed by `(pid, epoch, seq)` |
| `REC.meta.jsonl` | always | Process lifecycle (`start`, `exit`/`crashed`, `exec`/`exec-failed`), `library`, `invalid`, `cb-checked`, `table-changed`, `mark`, `extent`, `build-failed`, `ml_dispatch`, `program-exit`, `note` |
| `REC.events.jsonl` | unless `MTLREC_EVENTS=0` | Ordered host API trace keyed by `(pid, epoch, n)` |
| `REC.gpu.jsonl` | with snapshots unless `MTLREC_GPU_SNAPSHOT=0` | GPU-copied bindings, indirect args, and ICB ranges |
| `REC.blobs` | with snapshots or `MTLREC_AFTER=1` | Append-only content-addressed binary blob store (codecs `0`-`5`, 64 KiB aligned chunks) |
| `REC.after.jsonl` | with `MTLREC_AFTER=1` | Post-completion buffer bytes `[offset, alloc_length)` (`null` if failed CB or over cap) |
| `libs/` | on in-memory metallib load | `<first 12 bytes of sha256>.metallib`, shared across recordings in folder |

### Dispatch and binding fields

| Group | Fields (`Dispatch` / `BufferBinding`) |
|---|---|
| Identity & code | `fmt` (`2`, dropped on read), `seq`, `command_buffer`, `pid`, `epoch`, `kernel`, `library_kind` (`metallib`/`source`/`unknown`), `library_path`, `source`, `source_blob` (if `>= 1,024` UTF-16 units), `compile_options` (+ dynamic `libraries`), `function_constants` (`idx -> {type, value, raw}`, `"inf"`/`"-inf"`/`"nan"`), `caller_image`, `loader_image` |
| Launch & ICB | `dispatch_kind` (`threads`/`threadgroups`/`indirect`/`icb_exec`/`render`), `grid`, `threads_per_threadgroup`, `indirect_args` (12 B, or 24 B Metal 4), `icb_range_pending` (`{call, cmd}`), `threadgroup_memory`, `origin` (`rec:pid=N` + `mtl4`, `render(...)`, `indirect(...)`, `icb(...)`, `linked-functions`, `*(unsupported)`), `icb_exec`, `icb_fixups`, `pso_fixups`, `icb_pipelines`, `icb_resources`, `stage`, `render`, `skipped` (`dedupe`/`budget`) |
| Arguments & pointers | `buffers`, `bytes_args` (`{index, data[, attribute_stride]}`), `nil_buffers`, `resources` (`index: -1`), `pointer_fixups` (depth-3 BFS `{in, index/buffer, offset, target, target_offset[, aliases]}`), `private_unscanned_{buffers,resources}` (`>= 8 B`), `textures` (layout + optional `uid`/view/IOSurface/backing-buffer fields), `samplers` |
| Linked & pipeline | `linked_blob`, `linked_functions`, `linked_groups`, `linked_libraries`, `preloaded_libraries` (`MTLDynamicLibrary` with `install_name` + origin), `function_tables` (`{index, size, entries}`), `binary_archives`, `pipeline_options`, `pipeline_stats`, `acceleration_structures`, `rt_has_ift` |
| Binding fields | `index`, `length`, `offset`, `buffer_id`, `alloc_length`, `gpu_address`, optional `heap_{id,offset,size,type}`, `blob` (`{id, start, len}`), `data`/`data_before` (v1 base64), `data_valid`, `snap` (`"gpu"`), `resident` (`use`/`useResource`/`bound`/`heap`/`set`/`texture`/`indirect_range`/`alias`/`none`), `extent`/`extent_src`, `attribute_stride`, `logical_length` |

### Snapshot validity

`data_valid: true` is set only when no incomplete CB writes aliasing memory, no earlier queue CB
is enqueued-uncommitted, no encoded event wait is unsatisfied, no IO CB loads into the buffer, and
no incomplete CB holds an opaque encoder. At `commit`, the recorder re-hashes valid shared (and,
unless `MTLREC_SNAPSHOT_PRIVATE=0`, private) snapshots and emits `invalid` meta lines on mutation.
The reader trusts `data_valid` in `snapshot-validity` images except bindings with an `invalid`
line (or uncommitted CBs when `commit_recheck: true` lacks `cb-checked`). Format `<= 1.1` or
lines with `fmt` and no `start` line are inexact; `snap: "gpu"` without `invalid` takes exact
bytes from `REC.gpu.jsonl` (missing/unordered lines stay inexact). Inexact inputs cap dependent
findings at `SUSPECT`.

### Meta, events, GPU lines, and blob store

- Meta (`REC.meta.jsonl`): `start` (`format: "airlean-recording"`, `format_version: "2.5"`,
  `requires`, `env`, counts, optional `commit_recheck`/`blobs_path`), `exit`/`crashed` (async-safe
  crash signal sets `coverage.crashed: true`; optional `MTLREC_CENSUS=1`), `exec`/`exec-failed`,
  `library` (path/size/mtime/sha256), `invalid`, `cb-checked`, `table-changed`, `mark` (`pyhook/`
  emits `airlean:{args,kernel,at,lib,view,kcall,opdiff} `), `extent`, `build-failed`,
  `ml_dispatch`, `program-exit`, and `note` (`write-failed`, `unrecorded-child`, `late-load`,
  `api-validation`, `unwaited`, `late-residency`, `rotated`, `rotate-failed`,
  `guard-unprotect-failed`).
- Events (`REC.events.jsonl`): `buffer` (UID, length, storage, heap, hazard, `gpu_addr`),
  `cb`/`enc`/`end`/`enqueue`/`commit`/`complete`, `dispatch` (with `icb_exec`/`icb_call`/
  `icb_pending`), `barrier`/`q_barrier`/`fence_update`/`fence_wait`/`signal`/`wait`/`q_signal`/
  `q_wait`, `blit`/`indirect_read`/`sparse_map`, `mtl4`/`ml_dispatch`/`opaque_pass`, `wait_enter`/
  `present`/`host_wait`/`host_event`/`host_signal`, `argbuf_slot`/`purgeable`/`release`/
  `buffer_free`/`aliasable`/`allocator_reset`/`concurrent`. Guard mode (`MTLREC_GUARD=1`) maps
  CPU-visible pages `PROT_NONE` between `commit` and completion/wait, logging `host_access` on
  first fault (`guard_efault` is a reserved exit-3 reader event).
- GPU lines (`REC.gpu.jsonl`): `{seq, buffer, start, len, blob, status, unordered, pid, epoch}`
  written on completion (`status == 4` or Metal 4 post-commit event) by an injected pre-dispatch
  copy kernel (staging capped by `MTLREC_GPU_INFLIGHT`, default 1/8 working set, 1-4 GiB).
  Unordered bindings start invalid and untaint up to the first unordered write (`HazardBind.untaint`).
  Also captures direct/Metal 4 indirect args, ICB bindings, and GPU-written ICB ranges (`icbRan`
  keeps completed, ordered copies).
- Blob store (`REC.blobs`): 28-byte record header (`0-15` first 16 bytes of
  `SHA-256(kind || content)`, `16-19` content len LE, `20-23` stored len LE, `24` kind `0` raw /
  `1` chunk manifest, `25` codec, `26-27` zero). Codecs: `0` raw, `1` zlib, `2` `shuffle4+zlib`,
  `3` lz4 raw block, `4` `shuffle2+zlib` (FP16/BF16), `5` `uniform-fill` (1-byte constant).
  Configured via `MTLREC_BLOB_CODEC` (`auto` tries `5`, raw, zlib, shuffles) and
  `MTLREC_BLOB_LEVEL`; v2.5 splits on 64 KiB boundaries from buffer byte `0` (`aligned-chunks`).
  `MTLREC_BLOB_FILE` shares a store under `flock` (`airlean rec pack` inlines it).

### Versions and fail-closed reader policy

| Version | Added |
|---|---|
| `0` / `1.0` / `1.1` | Legacy unversioned (`0`); `format_version`, `requires`, `fmt`, `write-failed`, non-finite FC strings (`1.0`); `pid`/`epoch`, `icb` barrier, `library`, `enqueue` (`1.1`) |
| `1.2` / `1.3` | `requires: ["snapshot-validity"]`, `invalid`, `exec*`, `unrecorded-child`, `late-load`, `host_signal`, `env`, `skipped` (`1.2`); `REC.gpu.jsonl`, `snap: "gpu"` (`1.3`) |
| `2.0` / `2.1` | `requires: [..., "blob-store"]`, `REC.blobs`, `fmt: 2`, `release`, `concurrent`, `census`, `unwaited`, `late-residency`, `resident`, `caller_image`, linked functions, textures, `indirect_args`, `mtl4` (`2.0`); `function_tables`, `preloaded_libraries`, dynamic `libraries`, `table-changed` (`2.1`) |
| `2.2` / `2.3` | `icb_call` and GPU copies of ICB bindings (`2.2`); `requires: [..., "icb-range"]`, `icb_range_pending`, `icb_pending`, GPU ICB range copies, 24 B Metal 4 indirect args (`2.3`) |
| `2.4` / `2.5` | `requires: [..., "mtl4-order"]`, Metal 4 ordering events (`2.4`); `requires: [..., "aligned-chunks"]`, 64 KiB buffer-aligned blob chunks (`2.5`) |

Fail-closed reader policy: unknown major versions, unknown `requires` entries, malformed JSON,
missing required fields, or a `library` whose size/SHA-256 changed since recording exit `4` (a
torn last line is dropped with a warning; unknown keys stay in `extra`). Recording gaps
(`write-failed`, `seq`/`n` holes, missing `start`/`exit`/`exec`, unmatched dispatch/event,
non-allowlisted `unrecorded-child` or `late-load`, uncommitted CB without `exit`) exit `3` with
`recording:` coverage lines, and no ordering verdict crosses an event gap ([usage.md](usage.md#exit-codes)).

### Validation

`airlean rec validate` (`Rec/Validate.lean`, via `airlean-bin reccmd`) validates untrusted
recordings: field types, strict base64, allocation bounds (`offset + length <= alloc_length`,
fixups/extents/after/GPU slices in bounds), blob id/length presence in `REC.blobs`, size budgets
(`<= 2^40` B, strings `<= 64 KiB`, `mark.label <= 512 KiB`, `source <= 256 MiB`), grid bounds
(`< 2^64`), and key uniqueness (`(pid, epoch, seq)` and `(pid, epoch, n)`). It also reports
per-binding snapshot provenance (`exact`, `window`, `not captured`, `stale when encoded`,
`changed before commit`, `uncommitted command buffer`, `older recorder`, `no start line`,
`exact (GPU)`, `window (GPU)`, `GPU copy missing`, `GPU copy unordered`).
