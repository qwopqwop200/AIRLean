# Apple GPU behaviour where the Metal spec is silent

This page records what AIRLean assumes about Apple GPUs beyond the Metal Shading Language
(MSL) specification, what backs each assumption, and what it means for findings.

- [1. Execution model](#1-execution-model): SIMD width, lock-step, forward progress, barriers
- [2. Memory model](#2-memory-model)
- [3. Out-of-bounds access and uninitialised memory](#3-out-of-bounds-access-and-uninitialised-memory): device, threadgroup, uninitialised, misaligned
- [4. Arithmetic, math functions and back-end quirks](#4-arithmetic-math-functions-and-back-end-quirks): floating point, denormals, NaN, math functions, conversions, integer ops, airsmith and back-end anomalies
- [5. Atomics](#5-atomics)
- [6. Limits](#6-limits)
- [7. Metal 4 tensor ops](#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)
- [8. Textures](#8-textures)
- [9. What the interpreter models, and the tests that check it](#9-what-the-interpreter-models-and-the-tests-that-check-it)
- [10. Open questions](#10-open-questions)
- [11. Memory access cost (performance channel)](#11-memory-access-cost-performance-channel)
- [12. Driver and compiler bug ledger (Mesa KosmicKrisp)](#12-driver-and-compiler-bug-ledger-mesa-kosmickrisp)

AIRLean's kernel semantics live in the compiled Lean 4 evaluator (`lean/AIRLean/Sem/`, verified by
the `37` compiled native suites in `lean/CmdTest/NativeSuite*.lean` and the committed differential
dataset `tests/data/leandiff.tar.gz`). Operand-dependent APPROX rules live in
`lean/AIRLean/Sem/ApproxRules.lean`. *(Historical notes in individual subsections below cite probe
names and retired pre-migration Python reference symbols from the original hardware measurements.)*

Every fact carries a tag:

| Tag | Meaning and evidence |
|---|---|
| MEASURED | Measured on Apple Silicon hardware (originally Apple M4 Pro / Apple9, macOS 27.2 `26B123`, Metal toolchain `32023.922`, and later extended across M1, M2, M5 Pro, and M6). The evidence column names the historical measurement probe group or GPU test case from the pre-migration `eval/research/` / `tests/sem/` campaigns; active hardware validation uses `airlean doctor --probes`, `airlean/profiles/*.json`, `lean/AIRLean/Verdict/HwProfiles.lean`, `airlean-test native-suite`, and the `3` root pytest files in `tests/`. |
| MEASURED (one-off) | Measured once with a script that is not committed. Stated without the counts; treat it as weaker evidence. |
| DOCUMENTED | Apple documentation: the MSL specification v4.1, the Metal Feature Set Tables, or a WWDC talk. |
| REVERSE-ENGINEERED | Third-party work: Asahi Linux / Mesa `src/asahi`, dougallj's applegpu, Philip Turner's metal-benchmarks, or a paper. |
| UNKNOWN | Nobody has established it; we state what we assume. |

The `25` canonical trust-assumption IDs (`A-MEM`, `A-SIMD`, `A-CMD`, `A-MEASURED`, etc.) are
registered in [lean/AIRLean/Verdict/Assumptions.lean](../lean/AIRLean/Verdict/Assumptions.lean),
cited by `lean/AIRLean/Verdict/Trust.lean` and [docs/lean.md](lean.md), while per-chip hardware
profiles live in `airlean/profiles/*.json` and are synced into
`lean/AIRLean/Verdict/HwProfiles.lean` via `scripts/sync_hw_profiles.py`.

Measurements currently cover the builds with committed profiles under `airlean/profiles/*.json`
(synced into `lean/AIRLean/Verdict/HwProfiles.lean`: full 9/9 profiles on **Apple M4 Pro**
(`Apple9`) and **Apple M6** (`Apple11`) on macOS 27.2 `26B123`, **Apple M5 Pro** (`Apple10`) on
macOS 27.3 `26C62` and `26C91`, plus partial 7/9 profiles (with `AIRLMT02` tables and live
`diffexec`) on **Apple M1** (`Apple7`) and **Apple M2** (`Apple8`) on both macOS 26.7 `25G342` and
macOS 27.2.1 `26B131`; cross-generation differences are summarised in [Section 10](#10-open-questions)).
Behaviour the spec leaves undefined (out-of-bounds access, races,
uninitialised memory) can differ on unprofiled chips (such as M3) and other OS versions. AIRLean therefore never drops
an undefined-behaviour finding solely because it is silent on M4 Pro (the narrow exceptions that rely
on measured ordering — intra-SIMD-group lock-step, A-OBE spin-waits, and `strict_memflags` off —
are noted in their sections below); on untested chips/macOS builds — or on a partial profile that
has not verified the rule, source (`diffexec`, `fuzz`, `op-cpu-check`), or `measured`/`math_tables`
tag — `verdictcheck`'s `hwGate` caps those findings at `SUSPECT`. It uses these facts to:

- explain the consequence of a finding;
- choose the tier when the question is "can this be observed?";
- make the interpreter agree bit for bit with the GPU where the spec leaves the result open, and
  mark a value approximate (APPROX) where it cannot. A finding whose address, branch or divisor
  depends on an APPROX value is at most SUSPECT; data-only dependence does not lower a tier.

---

## 1. Execution model

### 1.1 SIMD width and partial groups

| Fact | Tag | Evidence |
|---|---|---|
| SIMD-group width is 32: `threadExecutionWidth = 32`, `threads_per_simdgroup = 32`. | MEASURED, DOCUMENTED (Feature Set Tables), REVERSE-ENGINEERED (applegpu: one PC and a 32-bit exec mask per SIMD-group) | `execution.partial_threadgroups` |
| With `dispatchThreads`, the edge threadgroup reports its actual size in `threads_per_threadgroup` (grid 100, tg 64: the edge group reports 36; 2D grid (20,7), tg (16,4): (4,3)). `dispatch_threads_per_threadgroup` keeps the requested size. | MEASURED | same |
| In a partial 2D group, `thread_index_in_threadgroup = x + y * actual_width`, and threads are packed into SIMD-groups by that index (a 4x4 edge group is SIMD-group 0, lanes 0..15). | MEASURED | same |
| In a partial SIMD-group, `threads_per_simdgroup` still reads 32; `simd_sum(1)` and `simd_ballot` see only the live lanes (4 lanes: ballot `0xf`). `simdgroups_per_threadgroup` counts the actual threads, `dispatch_simdgroups_per_threadgroup` the requested ones. | MEASURED | same |

**AIRLean:** the interpreter computes these builtins this way (`machine.builtin_value`).

### 1.2 Lock-step inside a SIMD-group

| Fact | Tag | Evidence |
|---|---|---|
| Lanes of one SIMD-group run one instruction stream under an exec mask. | REVERSE-ENGINEERED (applegpu: `r0l` mask stack, `if_icmp` / `pop_exec`) | dougallj.github.io/applegpu/docs.html |
| Convergent communication inside a SIMD-group without `simdgroup_barrier` (each lane stores its slot, then loads its neighbour's) was never stale: 0 stale reads in 5.2e8 per variant (`volatile threadgroup`, plain threadgroup, `volatile device`). | MEASURED | `execution.lockstep` (`ls_tg`, `ls_tg_plain`, `ls_dev`) |
| The same pattern between different SIMD-groups of one threadgroup was stale in most reads: SIMD-groups are not in lock-step with each other. | MEASURED | `ls_xsg` |
| Divergent communication (odd lanes write in one branch, even lanes read the neighbour in the other): the two sides run one after the other in an order the compiler chooses, the same in every run. The read side ran first in both source orders. | MEASURED | `ls_div`, `ls_div_rev` |
| Shapes with one outcome in every run: two guarded regions one after the other (the first region always ran first); a collective in one arm only (that arm ran first, so the other arm read the new values); a collective after lanes 24..31 returned (fresh neighbour values); one store instruction with every lane storing its own value to one word (lane 0's value stays); `if (l == 0) buf[0] = 5; out[l] = buf[0];` (lanes 1..31 read the old value: LLVM moved the load into the other arm). | MEASURED | probe `execution.lockstep_shapes` (`run_probes.py execution.lockstep_shapes`; not in the committed results) |
| WarpDRF (arXiv 2610.07541) found no reconvergence mismatches on M1/M4. Metal documents no rejoin rule. | REVERSE-ENGINEERED (paper) | |

**AIRLean:**

- A conflict between two lanes of one SIMD-group is SUSPECT. On this hardware it is not a source
  of run-to-run nondeterminism; its outcome is fixed by the compiler's branch schedule, which the
  interpreter does not reproduce. The message says whether the accesses are convergent or in two
  arms of a divergent branch, where the GPU result can differ from the interpreter's sequential
  order (`Machine.divergent_lines`: neither block reaches the other without a back edge).
- Regions one after the other are ordered under lock-step (`SimdOrder.before_ordered` in
  [lean.md](lean.md)); the two arms of a branch are not, but their order is the compiler's, not
  the run's, so such conflicts stay SUSPECT rather than DEFINITE.
- A collective orders two lanes only if both take part in it (`TGState.sg_ordered`; tests
  `tests/sem/test_sem_sync.py::test_divergent_collective_does_not_order_the_other_arm` and
  `test_same_simdgroup_messages_convergent_vs_divergent`).

### 1.3 Forward progress

| Fact | Tag | Evidence |
|---|---|---|
| A spin-wait inside one SIMD-group (lane 0 sets a flag, the other lanes spin in the other arm) did not deadlock in either source order: the compiler scheduled the store side first. This is not guaranteed. | MEASURED | `execution.forward_progress` (`fp_lane*`) |
| A SIMD-group waiting for another SIMD-group of the same threadgroup completes: all SIMD-groups of a threadgroup were co-resident on M4 Pro / macOS 27.2 (not guaranteed by the spec before Apple11). | MEASURED | `fp_sg` |
| Across threadgroups there is **no** progress guarantee beyond co-residency: with every threadgroup spinning on a flag set only by the last one, many early threadgroups gave up (they were not co-resident with the last). | MEASURED | `all_wait_for_last` (`fp_all`), `inter_threadgroup` |
| Progress litmus tests after Sorensen et al. (OOPSLA 2021), 32,768 threadgroups of 32 or 1024 threads, spins bounded at 2^21: a threadgroup waiting for an **earlier** one never gave up (393,216 waits; LOBE holds), nor one waiting for the adjacent later threadgroup (589,824 waits); the control, waiting for a threadgroup 16,384 positions later, gave up in 90-100%. A global spin lock taken by every threadgroup (2 to 8,192 threadgroups) never starved the holder. | MEASURED | `execution.progress_litmus` |
| The Feature Set Tables list "compute shader forward progress guarantees" only from Apple11. | DOCUMENTED | Metal-Feature-Set-Tables.pdf |

**AIRLean:** a spin loop on device memory written by a later threadgroup is an
occupancy-dependent hang, reported SUSPECT `occupancy-hang`. A release by an earlier threadgroup
is not reported; `lean/AIRLean/Model/Progress.lean` proves that sound under these measurements
(assumption A-OBE in [lean.md](lean.md)). How many threadgroups are resident at once is not
measured.

### 1.4 Barriers

| Fact | Tag | Evidence |
|---|---|---|
| Threads or whole SIMD-groups that have returned do not block `threadgroup_barrier`. | DOCUMENTED (MSL §6.10.1, "On Apple silicon..."), MEASURED | `execution.barriers` (`exit_whole_simdgroup_then_barrier`, `exit_odd_lanes_then_barrier`) |
| On M4 Pro (macOS 27.2), barriers are matched by **arrival count per SIMD-group, not by instruction**: two different `threadgroup_barrier` call sites in SIMD-group-uniform `if`/`else` arms synchronise with each other. | MEASURED | `two_barrier_sites_simdgroup_uniform` |
| Barrier divergence does **not** hang on M4 Pro (a barrier reached by one SIMD-group only, by 16 of 32 lanes, or in a loop with per-SIMD-group trip counts 2 and 3): the mismatched barrier pairs with whatever barrier or exit the other SIMD-groups reach next, deterministically. | MEASURED | `bar_skip_sg`, `bar_lane_div`, `bar_loop` |
| Mesa emits nothing for SIMD-group-scope barriers; a threadgroup barrier is one instruction preceded by waits on outstanding loads. `simdgroup_barrier` memory visibility and exited-lane safety are measured separately (`results.json` key `intrinsics/simdgroup_barrier`; divergent `simdgroup_barrier` branches/loops are not probed there). | MEASURED, REVERSE-ENGINEERED | `intrinsics/simdgroup_barrier`, Mesa `agx_compile.c`, `agx_insert_waits.c` |

**AIRLean:** barrier divergence is UB by MSL §6.10.1 and is reported as `barrier-divergence`. On
M4 Pro (macOS 27.2) its practical effect is mis-paired synchronisation, which becomes a race, not a hang.
A thread that returned before a barrier does not block it.

---

## 2. Memory model

Litmus tests on device memory, run on many concurrent threadgroup pairs with permuted locations
while the other threads stress the memory system (`memory.message_passing`,
`memory.store_buffering`, `memory.tg_barrier_device`; 163,840 trials per row).

| Test (message passing across threadgroups: the writer stores data then a flag; the reader spins on the flag, then reads the data) | Weak outcomes (flag 1, data 0) |
|---|---|
| plain `volatile device` stores and loads | **~20%** |
| `coherent(device)` plain stores and loads | **~20%** |
| plain data, relaxed atomic flag | **~31%** |
| relaxed flag + `threadgroup_barrier(mem_flags::mem_device)` on both sides | **~2%** |
| relaxed flag + `atomic_thread_fence(mem_device, seq_cst, thread_scope_threadgroup)` on both sides | **~32%** |
| device-scope seq_cst fence on the reader only | **~7%** |
| relaxed store, acquire load | **~7%** |
| relaxed atomics for both data and flag | 0 |
| plain data + device-scope seq_cst fence on both sides | 0 |
| `coherent(device)` data + seq_cst fence | 0 |
| device-scope seq_cst fence on the writer only | 0 |
| Metal 4.1 `memory_order_release` / `memory_order_acquire` flag (the `mem_flags` overload) | 0 |
| release store, relaxed load | 0 |
| release fence before the flag store, acquire fence after the flag load (device scope) | 0 |
| store buffering, relaxed atomics | ~0.6% |
| store buffering with seq_cst fences | 0 |
| device write by SIMD-group 0, read by SIMD-group 1 of the **same** threadgroup after `threadgroup_barrier` (`mem_none`, `mem_device` or `mem_threadgroup`) | 0 stale |

The exact counts are in `eval/research/results.json`. The writer-only fence row reads 0 here but does
not synchronise by the spec; see below.

Device-wide synchronisation patterns (`memory.sync_patterns`, kernels in
`tests/kernels/sem_sync.metal`, 100 runs each):

| Pattern | Correct ordering (release/acquire, or device-scope fences) | Relaxed atomics only |
|---|---|---|
| decoupled look-back scan, 512 threadgroups | 0 wrong runs | **every run wrong** |
| split-K semaphore, 256 threadgroups | 0 wrong runs | **every run wrong**, also with threadgroup-scope fences |
| "last block" reduction, 1,024 threadgroups | 0 wrong runs (fence or acq_rel counter) | **every run wrong** |

So a writer-side release is not enough on its own: the reader needs the matching acquire.
Threadgroup-scope fences and `threadgroup_barrier(mem_device)` do not order device memory between
threadgroups.

Literature and documentation:

- GPUHarbor (ISSTA'23) observed MP, LB, SB, R, S and 2+2W weak behaviours with relaxed atomics on
  26 Apple devices (M1/M2), and no coherence violations. (REVERSE-ENGINEERED)
- MSL §4.8: device memory has threadgroup coherence by default; `coherent(device)` is needed for
  cross-threadgroup visibility. MSL §6.16.1: relaxed atomics give atomicity and a per-location
  modification order only. Metal 4.1 adds acquire, release and acq_rel. (DOCUMENTED)
- Mesa implements cross-workgroup memory barriers as cache flushes. (REVERSE-ENGINEERED)

Two caveats: the read-read coherence probe (`memory.corr`) never caught an intermediate value, so
it says nothing either way; and same-threadgroup visibility without a device barrier reflects a
shared L1, not a guarantee.

**AIRLean:**

1. Cross-threadgroup races on device memory are observable, including "plain data + atomic
   flag" publication, so they are reported DEFINITE.
2. Happens-before through atomics and fences is modelled (stage B: `lean/AIRLean/Sem/RaceDet.lean`;
   witness replay: `lean/AIRLean/Check/SyncRace.lean` via certified non-reachability `checkCutB`
   across all valid `rf`; the interpreter: `tests/sem_ref/machine.py`). A release (an ordered store, or a device-scope fence
   before a relaxed store) read by an acquire (an ordered load, or a relaxed load followed by a
   device-scope fence) orders the accesses around it, so look-back scans, split-K semaphores and
   last-block reductions written that way are not reported. With relaxed atomics only,
   threadgroup-scope fences, or `threadgroup_barrier(mem_device)` as the only ordering between
   threadgroups, the race is reported with `details.relaxed_only`: DEFINITE when the reader spins
   until the flag is set, SUSPECT when the access is guarded by a schedule-dependent value such
   as the result of a last-block `fetch_add`. A fence on one side only, or an acquire load of a
   relaxed store, does not synchronise. Orderings the Metal model does not guarantee and that
   were not seen to fail (`mem_flags` without `mem_device`, LLVM IR fences) give SUSPECT.
3. `threadgroup_barrier(mem_none)` used for device-memory communication inside one threadgroup
   works on M4 Pro (macOS 27.2); by default (`strict_memflags` off) the barrier is treated as ordering those
   accesses and is not reported, and with `strict_memflags` on it reports SUSPECT ("separated by a
   barrier whose mem_flags do not cover ...").

---

## 3. Out-of-bounds access and uninitialised memory

### 3.1 Device memory

| Fact | Tag | Evidence |
|---|---|---|
| OOB loads far beyond a buffer (+64 B up to +1 GiB, -16 KiB, -16 MiB) return **0** with **no fault**: no command-buffer error, and the next dispatch works. OOB stores there are silently dropped. | MEASURED | `oob.no_validation` (`device`) |
| Small `MTLBuffer`s are **sub-allocated contiguously** (64 buffers of 256 B sit 256 B apart): an OOB read past one returns its neighbours' data, an OOB store sweep corrupted other buffers, and `a[-1]` of a 64-byte buffer returned a neighbour's data. | MEASURED | `small_buffer_neighbours` |
| In a placement heap, `A[len + k]` reads and writes the adjacent buffer `B`, even when `B` is not bound. | MEASURED | `adjacent_heap_buffers` |
| Under **shader validation** every OOB access above is reported ("Invalid load/store in 'device' or 'constant' address space at offset N"); buffers are then placed far apart, OOB loads return 0 and stores are dropped, so validation suppresses the corruption it reports. | MEASURED | `oob.shader_validation` |
| An index before the binding offset but inside the same `MTLBuffer` reads real data and is **not** reported by validation. | MEASURED | `binding_offset_before_binding_*` |
| OOB behaviour is undefined: it faults on unmapped memory and silently corrupts adjacent buffers. | DOCUMENTED (WWDC20 10616) | |
| AGX has no hardware buffer bounds checks; Asahi's "soft fault" mode makes unmapped loads return 0 and drops unmapped stores, and macOS behaves as if it ran with an equivalent setting. | REVERSE-ENGINEERED (Mesa `asahi_drm.h`) | |

**AIRLean:**

- Device OOB writes are real corruption hazards on M4 Pro / macOS 27.2: they hit neighbouring
  sub-allocated buffers, which is how MLX and PyTorch allocate small tensors (other chips or OS
  builds may fault or place buffers differently). OOB reads silently return neighbour data or 0.
- An OOB access is DEFINITE from stage B, and CONFIRMED when shader validation reports it on
  exact inputs. Stage B's bound is the whole `MTLBuffer`, like validation's (bytes before the
  binding are legal).
- A replay under validation does not show the corruption; a user-level repro must run without
  validation.

### 3.2 Threadgroup memory

| Fact | Tag | Evidence |
|---|---|---|
| On M4 Pro (Apple9), threadgroup addresses behave as a 64 KiB window: indices wrap modulo 16,384 words. With `a[64]` and `b[64]` allocated, `a[64..127]` reads and writes `b`, and `a[16448]` and `a[65600]` alias `a[64]` = `b[0]`. | MEASURED | `oob.no_validation` (`threadgroup_map`) |
| Beyond the threadgroup allocation, loads return 0 and stores are dropped; threadgroups reading past their allocation saw no other threadgroup's data. | MEASURED | `oob.no_validation` (`threadgroup`, `threadgroup_map`) |
| Shader validation reports threadgroup OOB only **beyond the whole threadgroup allocation**: `a[64]` overwriting the neighbouring variable `b` is **not** reported. | MEASURED | `oob.shader_validation` (`threadgroup`) |
| The threadgroup memory offset is 16-bit in the AGX ISA. | REVERSE-ENGINEERED (Mesa `agx_nir_lower_shared_bitsize.c`) | |

**AIRLean:** a per-variable threadgroup OOB access from stage B is a real bug the validation
layer cannot see. It stays DEFINITE, cannot become CONFIRMED through validation, and the message
says so.

### 3.3 Uninitialised memory

| Fact | Tag | Evidence |
|---|---|---|
| Uninitialised threadgroup memory reads as **0**: on the first dispatch, after a dispatch that filled threadgroup memory with markers, and across 8,192 threadgroups that each read, then filled it. | MEASURED | `oob.no_validation` (`initial_contents`) |
| Uninitialised thread-private (stack) arrays read as 0 (volatile loads of an uninitialised `alloca` are kept in the AIR). | MEASURED | `private_peek_*` |
| Since M3, "Dynamic Caching" allocates registers, threadgroup and stack memory from one on-chip cache at run time, which plausibly explains the zero fill. | DOCUMENTED (Apple tech talk 111375: the mechanism, not the zero fill) | |
| Behaviour on M1/M2 and other OS versions. | UNKNOWN | |

**AIRLean:** uninitialised reads stay DEFINITE: they are UB, LLVM may exploit `undef`, and other
chips may expose stale data. On M4 Pro (macOS 27.2) the visible symptom is "reads 0", so a repro there is usually
silent; the message says so.

### 3.4 Misaligned access

| Fact | Tag | Evidence |
|---|---|---|
| Plain loads and stores at a misaligned address are rounded down to the natural alignment of the scalar element: a `uint` at +1 or +2 reads +0; a `float4` at +6 behaves as at +4 (elements are 4-aligned, not 16-aligned); a `ushort` at an odd offset reads the even offset. | MEASURED | `atomics` (`misaligned`) |
| 4-byte atomics at +1, +2 or +3 update bytes 0..3; at +6, bytes 4..7. | MEASURED | same |
| Shader validation reports none of these. | MEASURED | `atomics.misaligned_validation` |
| Hardware rounds addresses down to the access alignment. | REVERSE-ENGINEERED (applegpu `device_load`) | |
| A vector load whose elements are aligned but whose vector is not is compiled differently by context: a single `half4` load at +2 bytes returns the right elements, but four consecutive `half4` loads in an unrolled loop are merged, and the merged load rounds the address down to 4 bytes (+2 reads +0, +6 reads +4). | MEASURED | `eval/research/probes/misaligned_merged_loads.py` |

**AIRLean:** an access below its element's natural alignment is a silent wrong-address access:
DEFINITE `misaligned`. An access whose elements are naturally aligned (a `half4` at +2, a
`float2` at +4) may or may not go wrong, depending on how the compiler splits or merges it: it
is SUSPECT, and becomes CONFIRMED only when the GPU result matches a merged load's and differs
from the per-element one ([analyses.md](analyses.md), stage D).

---

## 4. Arithmetic, math functions and back-end quirks

The probes compare GPU results bit for bit with binary64 references rounded once, with and
without flush-to-zero (FTZ).

### 4.1 Basic arithmetic

Safe is `MTLMathModeSafe` / `-fno-fast-math`; fast is the default `-ffast-math`.

| Operation | fp32 safe | fp32 fast | fp16 (both) | bf16 (both) |
|---|---|---|---|---|
| `+ - *` | correctly rounded (CR), FTZ on input and output | CR + FTZ | CR, denormals kept | CR via fp32, FTZ |
| `x / y` | CR + FTZ | **not CR**: up to 1.74 ulp (`fdiv fast` = a·rcp(b)) | CR | CR via fp32 + FTZ |
| `1 / y` | CR | up to 1 ulp | CR | CR |
| `sqrt` | `precise::sqrt` / `air.sqrt`: CR | `fast::sqrt`: up to 1.76 ulp | CR | via fp32 |

Evidence: `fp.arithmetic`, `fp.math_ulp` (MEASURED); Mesa lowers fdiv to a·rcp(b) and sqrt to
x·rsqrt (REVERSE-ENGINEERED); MSL Tables 8.1 and 8.2 (DOCUMENTED).

- **Compiler flags.** The default `mathFloatingPointFunctions` is *fast* even in safe math mode,
  so plain `sqrt` is `air.fast_sqrt`. `-fno-fast-math` emits `air.sqrt` and `air.rsqrt` and keeps
  `fdiv` unflagged; `-fmetal-math-mode=safe` still emits `air.fast_sqrt`, `air.fast_rsqrt` and
  `air.fast_exp` unless fp32 functions are set to precise. `air.compile.denorms_disable` is
  present under every flag combination tried.
- **half `x / c` with a constant divisor** (safe math) is not CR: the back end computes
  `x * half(1 / c)` in fp32 and rounds once. A power-of-two `c`, a loaded `c` and fp32 are CR. The
  AIR is a plain `fdiv half %x, 0xH4200`, which LLVM defines as correctly rounded. MEASURED (M4
  Pro, toolchain 32023.922). **AIRLean:**
  such a quotient is APPROX when the divisor is computed from constants only and its reciprocal
  is not exact (`compile.FnCompiler.c_fadd`;
  `tests/symb/test_airsmith.py::test_half_division_by_a_constant_is_approximate`).
- **Narrow operands.** fp32 precise `sqrt`, `rsqrt` and `1.0f / x` are **not** correctly rounded
  when the operand is a half or bfloat converted to float: over all positive normal halfs, a
  sizeable share of results is 1 ulp off, in both directions. The same values given as float are
  CR, and so are `x / y`, `2.0f / x`, `-1.0f / x` and `precise::divide` on converted halfs. The
  back end folds the conversion into the operand: `fpext`, vector `air.convert.f.*f32.f.*f16`, and
  the value through `fneg`, `fabs`, `extractelement`, `insertelement` and `shufflevector` all show
  it; a `select` between a converted half and a float does not, nor `uitofp` of a ushort. MSL
  Table 8.1 lists precise sqrt and rsqrt as correctly rounded, so this is a back-end deviation.
  MEASURED (`tests/sem/test_diffexec.py::test_sqrt_of_half_converted_to_float_real_gpu`).
  **AIRLean:** the result of `air.sqrt` / `air.rsqrt` (f32) and of `fdiv float 1.0, x` whose
  operand is such a value is APPROX (`intrinsics._narrow_values`), as is a `phi` with such an
  incoming value, `rint`, `floor`, `ceil`, `trunc` and `round` of it, and `x / y` with a numerator
  the back end may fold to 1.0. Values passed through a call to a non-inlined function are not
  tracked (AIR kernels are normally fully inlined).
- **min / max with a constant, converted to half.** `half(min(c, x))` with a float constant `c`
  half cannot represent is not CR: where `c` wins, the GPU returns `c` rounded **toward zero**
  (2051 gives 2050 where RNE gives 2052; -65501 gives -65472; 70000 gives 65504 where RNE gives
  inf; 1e-7 gives 2^-24). This holds for `min`, `max`, `fmin`, `min(x, c)`, `x > c ? c : x`,
  `x < c ? c : x`, the upper bound of `clamp`, a lane of a `float4` min and
  `half4(min(float4(c), x))`, in safe and fast math; every differing value is `c` rounded toward
  zero. Results where `x` wins are CR, except the select forms in fast math, which also compare in
  half near `c`. The lower bound of `clamp` is correct, but its upper bound `FLT_MAX` is itself
  such a constant (`clamp(inf, c, FLT_MAX)` gives 65504). Correctly rounded: the same `min` with
  `c` from a buffer, a `min` whose float result has another use, and the conversion to bfloat.
  The AIR is a plain `fptrunc`, which rounds to nearest even, and a plain float-to-half
  conversion is RNE on the same GPU (4.7), so this is a back-end deviation. MEASURED
  (`anomalies.half_minmax_constant`, `half_minmax_constant_fast`). **AIRLean** labels rather than
  models it: the result of a float-to-half `fptrunc` or `air.convert.f.*f16.f.*f32` whose operand
  is (a lane of) an `air.[fast_]fmin`/`fmax` with such a constant, an `air.[fast_]clamp` with such
  an upper bound, or a `select` with such an arm, is APPROX (`intrinsics.minmax_const_operand`),
  also when the GPU would not narrow it. A constant the back end folds counts too
  (`half(max(x, min(-6.679f, 0.5f)))` gives -6.6758 on the GPU): an operand computed from
  constants only (`intrinsics.folds`), a function constant, another program-scope constant, a
  value stored in an alloca (at -O0 every value passes through one), the result of a function -O0
  leaves as a call, a `phi` or select arm, and an integer select converted to float
  (`half(float(c ? u : 326006236u))` gives 65504 where RNE gives inf). Tests:
  `tests/sem/test_diffexec.py::test_half_of_min_with_inexact_constant_*`,
  `tests/symb/test_airsmith.py::test_half_of_min_with_an_inexact_constant_at_o0_is_approximate`,
  `test_half_of_a_selected_large_integer_is_approximate`.

### 4.2 FMA contraction

- `a*b + c` written as one expression is fused in both math modes (the front end emits
  `llvm.fmuladd`); `#pragma clang fp contract(off)` gives unfused results.
- `t = a*b; o = t + c` with fast math (AIR: `fmul fast`, `fadd fast`) is fused by the back end
  when the product has no other use (fp32, half, and bfloat as an fp32 fma rounded to bfloat), and
  `a / b + c` is `fma(a, rcp(b), c)`. When `t` is also stored, the sum is unfused.

MEASURED (`fp.contraction`; `tests/sem/test_sem_intrinsics_hw.py::test_fast_mul_add_is_fused`).
**AIRLean** models `fmuladd` as fused. A `fadd` / `fsub` with `fast` or `contract` flags whose
operand is such an `fmul` with an inexact product, or such an `fdiv`, is APPROX, since whether the
back end fuses it depends on the other uses (`compile._contracted`).

### 4.3 Denormals

MEASURED (`fp.denormals`), the same in safe and fast math; x is an fp32 denormal (3·2^-140).

| Operation | Flushed? |
|---|---|
| `x+0`, `x*1`, `fma(x,1,0)`, `x/1`, `sqrt(x)`, `2^-100·2^-30` (denormal result), `(half)x`, `x*2^126`, `saturate(x)`, `int(x·2^149)` | **flushed** (input and output) |
| `x == 0` | **true**; `x > 0` is false: compares flush |
| `fmin`, `fmax`, `abs`, `-x`, `copysign`, `clamp(x,-1,1)`, select, bit copy | **not flushed**: the operand is returned unchanged |
| `ldexp(x, e)` | **flushed**: a denormal x, and every result below `FLT_MIN` before rounding (`ldexp(0x1.fffffep22, -149)` is 0, not `FLT_MIN`) |
| `precise::fmod(x, y)` | a denormal x with a normal or infinite y is returned **unflushed**; a denormal y gives NaN, a denormal result 0 |
| `dot`, `simdgroup_multiply_accumulate` (fp32, bfloat) | **flushed** at every step |
| half denormals (`x+0`, `x*1`, fma, products, `(half)(float)2^-20`, half to float) | **kept** |
| bfloat denormals (`x+0`, `x*1`, `x/1`, fma, products, float to bfloat of an fp32 denormal) | **flushed**: bfloat arithmetic is fp32 arithmetic |
| bfloat to float | exact; denormal kept |

**Flushing on the exact value.** An fp32 product, quotient or fma is flushed on its exact value,
before rounding: when the exact value is below `2^-126` in magnitude, the result is a zero of its
sign, also where rounding would give `2^-126`. `0x20000800 * 0x1FFFF000` (exact
`2^-126 (1 - 2^-24)`) is +0 and `fma(2^-125, 2^-125, -2^-126)` is -0. The same holds for each step
of `dot`, `simd_product`, fast division `x * rcp(y)`, `matmul2d` and
`simdgroup_multiply_accumulate`, and bfloat `fma` / `a * b + c`. A sum or difference of fp32 values
below `2^-126` is exact, so `+` and `-` are unaffected; `ldexp` follows the same rule; half keeps
denormals. MEASURED (`tests/sem/test_sem_intrinsics_hw.py::test_tiny_results_flush_on_the_exact_value`,
`tests/sem/test_sem_fastdiv_hw.py`,
`tests/sem/test_sem_tensor_hw.py::test_matmul2d_tiny_steps_flush_on_the_exact_value`). **AIRLean:**
`fp.rz32` (the binary64 value flushed, then rounded) and `tensorops.fma32z` in the interpreter;
`Float.tinyFix` in the Lean evaluator's `binop`, `fma` and `air.divide`.

Mesa states that AGX flushes fp32 denormals and that fmin/fmax are compare-and-select without
flush (REVERSE-ENGINEERED, `agx_nir_lower_fminmax.c`). The Feature Set Tables list fp32 denormals
only from Apple11 (DOCUMENTED).

### 4.4 fmin / fmax ties

MEASURED on all 81 pairs over {±1, ±d1, ±d2, ±0, NaN}, safe and fast (`tests/sem/test_sem_hw.py`):

- **NaN.** A NaN operand loses.
- **Comparison.** fp32 operands are compared after flushing; the chosen operand is returned
  unflushed.
- **Ties.** On a tie (±0 vs ±0, denormal vs zero, d vs d) the **second operand** is returned:
  `fmax(-0, +0)` is +0 and `fmax(+0, -0)` is -0.
- **Constants.** The back end moves a constant first operand to the second slot, so
  `fmax(-0.0f, x)` returns -0 for x = +0 or a denormal.
- **Folded constants.** The swap also applies to an operand that becomes a constant only after
  the back end folds it: `fmin(rint(fmax(0.0f, 0.5f)), x)` returns +0 for x = -0 and for
  x = -1e-45 (MEASURED, `anomalies.minmax_folded_tie`). What the back end folds cannot be read from
  the AIR. **AIRLean:** a tie between operands with different bits (+0 / -0, a denormal and a
  zero) is APPROX unless both operands are constants, loads or arguments
  (`intrinsics._folded_ties`).
- **Saturate patterns.** `fmax(fmin(x, 1), 0)`, `fmin(fmax(x, 0), 1)` (either operand order) and
  `clamp(fmin(x, 1), 0, hi)` compile to the saturate of `clamp(x, 0, 1)` below: x = NaN gives +0
  where the AIR gives 1. `fmax(fmin(x, 2), 1)` and `fmin(fmax(x, -1), 0.5)` are not affected.
  **AIRLean:** when x is NaN, a zero or a denormal, the outer result is APPROX
  (`intrinsics._saturate_nest`).
- **Common subexpressions.** Within one kernel the back end may merge `fmax(x, y)` and
  `fmax(y, x)`; the second call then returns the first call's tie winner. Not modelled; stage D
  treats a tie between different bits as approximate when the swapped call exists (Lean
  `Sem/DiffExec.lean`, `_dx_backend`).

Derived operations, MEASURED on the full {±1, ±d1, ±d2, ±0, 1, 2.5, NaN} tables, fp32 and half
(`tests/sem/test_sem_hw.py::test_clamp_constant_bounds_bit_exact`, `test_fmedian3_bit_exact`,
`test_simd_reductions_bit_exact`):

- **`clamp(x, lo, hi)`** is `fmin(fmax(x, lo), hi)` under the rules above, except that a constant
  `x` wins its tie with `hi` (`clamp(0.0f, -2.5f, x)` is +0 for x = -0 or a negative denormal).
  **AIRLean:** a clamp tie between operands with different bits is APPROX unless `x` is a load or
  an argument and the bounds are constants, loads or arguments (`intrinsics._folded_ties`). The
  constant bounds `[±0, 1]` are a saturate: NaN gives +0, every value ≤ 0 (including -0) gives
  +0, fp32 denormals give +0, positive half denormals are kept.
- **`fmedian3(x, y, z)`** is `fmin₁(fmax₂(x, y), fmax₁(fmin₂(x, y), z))`, where ₂ returns the
  second operand on a tie and ₁ the first; a constant `x` is swapped with `y`; the result is never
  flushed. fp32 `fmedian3(NaN, NaN, z)` depends on the back end (NaN alone, z next to other
  min/max of the same operands); not modelled, approximate in stage D.
- **`fmax3` / `fmin3`** are nested fmax / fmin.
- **`simd_max` / `simd_min` / `quad_max` / `quad_min`** return the operand of the lowest lane
  among those that compare equal (after flushing, for fp32); NaN lanes lose; the operand is
  returned unflushed; every lane gets the same value.

### 4.5 NaN

MEASURED (`fp.nan`, safe math; `tests/sem/test_sem_hw.py::test_nan_canonicalisation_*_bit_exact`):

- **Arithmetic results** are the canonical NaN `0x7fc00000` (`p+1`, `p*1`, `p+q`, `0/0`,
  `inf-inf`, `sqrt(-1)`, `log(-1)`, fma, exp): input payload and sign are dropped.
- **Sign-bit operations** (`-p`, `abs(q)`, `copysign`) keep the payload and change only the sign.
- **min / max** with one NaN return the other operand.
- **Conversions.** Half NaN is `0x7e00`, bfloat NaN `0x7fc0`, int(NaN) = uint(NaN) = 0. Float to
  half and half to float drop sign and payload: `(half)q` is always `0x7e00`, `(float)h`
  `0x7fc00000`.
- **half** arithmetic gives `0x7e00`; half `copysign` keeps the payload. Half `-h` and `abs(h)`
  of a NaN depend on the back end (a stand-alone negation returns `0x7e00`; one folded into
  another instruction as a source modifier only flips the sign). The interpreter keeps the
  payload; stage D treats such a result as approximate.
- **Folded NaNs.** A NaN the compiler computes from constants keeps the sign and payload of its
  NaN operand, as LLVM's folding does: with a function constant `FN = 0xffc00001`,
  `as_type<uint>(fma(FN, 2.0f, x))` is `0xffc00001` at -O2 and -O0, although `x` is loaded at run
  time. The same operation on a NaN loaded at run time gives `0x7fc00000`.
- **Fast math** folds `x/x` to 1 and `x-x` to 0, so NaN handling is UB there (MSL §8.1).

**AIRLean:** arithmetic results, conversions and `fpext` give the canonical NaN; moves, selects,
loads, stores and sign-bit operations keep the bits (`fp.canon`). Because the GPU may keep a
folded NaN's bits, whatever depends on the sign or payload of an arithmetic NaN is APPROX
(`fp.arith_nan`): a `bitcast` of it (unless its only uses are the NaN, infinity and normal tests
metal_stdlib writes as an `and` with a constant compared with constants), `copysign` with it as
the sign, and an integer load of its bytes after it was stored as a float. Whether a value is NaN
stays exact. A canonical NaN read from memory counts as arithmetic; other NaNs read from memory
keep exact bits. Tests: `tests/sem/test_diffexec.py::test_bits_of_an_arithmetic_nan_are_approximate`,
`tests/symb/test_airsmith.py::test_bits_of_a_folded_nan_are_approximate`.

### 4.6 Math functions

ULP error against a float64 reference over 2^20 random inputs per function in the stated
domains; the spec column is MSL Table 8.1. MEASURED (`fp.math_ulp`).

| Function | precise max ulp | fast max ulp | spec (precise) |
|---|---|---|---|
| exp / exp2 / exp10 | 1.40 / 1.44 / 1.40 | **63.3** / 1.44 / **74.8** (x up to 88) | 4 |
| log / log2 / log10 | 2.50 / 2.87 / 2.70 | 3.84 / 2.87 / 3.65 | 4 |
| sin / cos (\|x\| ≤ 100) | 2.62 / 2.61 | same as precise | 4 |
| tan | 3.94 | 4.99 | 6 |
| tanh | 2.52 | **19,270** near 0 (absolute error 2e-7, from (e^2x-1)/(e^2x+1)) | 5 |
| sinh / cosh | 2.76 / 1.81 | **6,027** / 63 | 4 |
| asin / acos / atan | 2.74 / 2.78 / 2.78 | 3.3 / 3.4 / 3.0 | 4 / 4 / 5 |
| asinh / acosh / atanh | 3.88 / 2.35 / 3.74 | **inf** for large negative x / 12.6 / **793,563** near 0 | 4 / 4 / 5 |
| sqrt / rsqrt | **0.5 (CR)** / **0.5 (CR)** | 1.76 / 0.65 | CR |
| pow | 1.52 | 31.8 | 16 |
| half exp, log, sin, cos, tanh, rsqrt, exp2, log2 | ≤ 0.5 ulp | - | 1 |

All precise functions meet Table 8.1, and the fast ones behave as the Table 8.2 formulas predict
(exp(x) = exp2(x·log2 e), hence the error growing with |x|; tanh and sinh are built from exp and
cancel near 0; asinh is log(x + sqrt(x²+1))). exp2, log2, sin and cos are the same instruction in
precise and fast math. cospi's large max ulp in `results.json` is a reference artefact at its
zeros (absolute error 1.2e-7).

**Bit-exactness** (MEASURED, `fp.half_math_exhaustive`, `fp.math_ulp`, `fp.arithmetic`
(`f32_fast`), `fp.rcp_model`; safe and fast gave identical half results):

| Function | Correctly rounded results |
|---|---|
| half `rsqrt`, `sqrt`, `1/x` | all 65,536 (`fp.half_math_exhaustive`) |
| half `exp2`, `log2`, `exp`, `log`, `cos`, `exp10`, `log10`, `sin`, `tanh` | all but 1 to 7 of 65,536 (`fp.half_math_exhaustive`) |
| fp32 `exp2` (precise = fast) | 63.8% of finite test domain, max 1.44 ulp (`fp.math_ulp`) |
| fp32 `log2` (precise = fast) | 49.0% of finite test domain, max 2.87 ulp (`fp.math_ulp`) |
| fp32 `precise::rsqrt`, `precise::sqrt` | 100% for float inputs (not for a converted half, 4.1) |
| fp32 `fast::rsqrt` / fast `1/x` / `fast::sqrt` | 95.7% (max 0.65 ulp, `fp.math_ulp`) / 89.6% (max 1 ulp, `fp.arithmetic.f32_fast`) / 70.0% (max 1.76 ulp, `fp.math_ulp`; 71.7%, max 2 ulp in `fp.arithmetic.f32_fast`) |

Half `x / y` of two computed values is CR on all 2^32 pairs in safe and fast math (MEASURED
(one-off)).

**Hardware reciprocal.** On M4 Pro (Apple9), fp32 fast `1/x` depends only on the mantissa: the result for x = m·2^e
is the result for m scaled by 2^-e (FTZ on input and output). A table of offsets from the CR
result (-1, 0 or +1 ulp) for all 2^23 mantissas, plus that scaling, reproduces fast `1/x` bit for
bit, and fast `x / y` is exactly `fl(x · rcp(y))` with FTZ (`fp.rcp_model`). **AIRLean:**
`lean/AIRLean/Sem/FastDiv.lean` models the division using measured GPU reciprocal tables cached
under `out/cache/rcp/` (or `<AIRLEAN_OUT>/cache/rcp/`). An fp32 `fdiv fast` whose result reaches an
address, a branch or an integer conversion is computed as `fl(x · rcp(y))` and is exact; other fast
divisions stay APPROX, as does every fast division when no table is provided. The Lean evaluator,
the taint monitor, and the witness replay (`airlean-check`) take the table (`--rcp`, gated on
verified `allows_measured_tags && fp32_ftz` profiles in `lean/Cmd/AirCheck.lean`): when
`ftz && measuredRcp`, computed-divisor index-path fast fp32 divisions are exact in witness replay
while subnormal operands/results stay unknown (and fast divisions stay unknown/SUSPECT without
`--rcp` or on unverified/non-FTZ profiles).

**Measured tables** (`lean/AIRLean/Sem/MathTab.lean`, cached under `out/cache/mathtab/` or
`<AIRLEAN_OUT>/cache/mathtab/`):

- **Half functions.** `air.<f>.f16` for exp, exp2, exp10, log, log2, log10, sin, cos, tan, asin,
  acos, atan, sinh, cosh, tanh, asinh, acosh, atanh, sinpi, cospi and tanpi: one table of 65,536
  results each. Safe and fast math give the same results (`fast::exp(half)` promotes to fp32).
  The sign of a NaN result depends on the kernel around it.
- **fp32 `fast::rsqrt`.** rsqrt(m · 2^e) = R[e odd][m] · 2^-(e - (e odd))/2, R the CR value of the
  mantissa plus -1, 0 or +1 ulp: two tables of 2^23 offsets. A zero or denormal gives an infinity
  of its sign, a negative value NaN, +inf gives +0. The precise variant does not fit this model.
- **fp32 `fast::sqrt`** is x · rsqrt(x), rounded once (a zero or denormal gives a zero of its sign).
- **fp32 `exp2`** (one instruction for precise and fast): F = floor(x · 2^23) in fixed point,
  exp2(x) = T[F mod 2^23] · 2^(F div 2^23), T a table of 2^23 values in [1, 2); |x| < 2^-23
  gives 1, a result below 2^-126 gives +0, x ≥ 128 gives +inf.
- **fp32 `fast::exp`, `fast::exp10`** are exp2(fl(x · c)), c = log2(e) and log2(10) rounded to
  fp32 (`0x3FB8AA3B`, `0x40549A78`).
- **Not tabled.** fp32 `log2` (it is not e + L[m]); precise exp, exp10, log, sin, cos, tan, tanh
  and pow match no table model tried and stay approximate.
- **Context.** Under fast math the back end rewrites some expressions around these calls, so the
  call does not compute what the table says: `exp(a) * exp(b)`, `exp2(a) * exp2(b)`,
  `sqrt(x) * sqrt(x)`, `b / sqrt(a)` (to `b * rsqrt(a)`), and a constant factor of an exp operand,
  which joins the product by log2(e) (`exp(a * 0.3f)`, `exp(a - b * 0.3f)`, `exp(a / b)`,
  `exp10(a * 0.3f)`). In safe math every context matched.

**AIRLean:** math functions are an accuracy model (APPROX), except the measured tables above on a
GPU whose tables have the hash recorded in `mathtab.KNOWN` (another GPU's tables are not used). A
tabled call is exact when its operand is computed (not folded), not another math call, for exp /
exp10 not a product, and no use of its result is a division, a fast product, a math call, a phi
or a store to private memory (`intrinsics._tab_exact`; Lean `Sem/MathTab.lean`, the same rule).
Half `rsqrt`, `sqrt` and `1/x`, and fp32 `precise::sqrt` / `precise::rsqrt`, are CR and therefore
exact, except fp32 `sqrt`, `rsqrt` and `1/x` of a converted half or bfloat (4.1).

### 4.7 Conversions

MEASURED (`fp.conversions`: 2^20 random fp32 bit patterns plus specials; safe and fast identical):

- **float to half:** RNE; a denormal fp32 input gives 0; 65520 gives inf. Not so for the result of
  a min / max with a constant half cannot represent (4.1).
- **float to bfloat:** RNE with FTZ on the input (plain RNE differs exactly on fp32 denormal
  inputs, which the GPU flushes); NaN gives `0x7fc0`.
- **float to int / uint / char / short:** truncation toward zero, saturating, NaN gives 0
  (`fp.air_float_to_int`).
- **int to float:** i32 to f32, u32 to f32 and i32 to f16 are RNE.
- **Exhaustive checks** (MEASURED (one-off)): float to half and float to bfloat with the rules
  above on all 2^32 fp32 patterns; half to float, half to bfloat, bfloat to half, half to short /
  ushort / int / uint / char, short / ushort to half on all 65,536 halfs. bfloat to float keeps the
  NaN payload and sign (the interpreter gives the canonical NaN and treats its bits as unknown).
  The interpreter's and Lean's conversions are these rules; the witness replay still takes every
  conversion to half or bfloat as unknown, because it does not mirror the context rules of 4.1.
- **64-bit int to float:** `air.convert` from i64 / u64 to f32, f16 and bfloat, and from i32 / u32
  to f16, is RNE, with one exception: **i64 to f16 gives ±inf for 65504 < |x| < 65520**, where RNE
  gives ±65504 (u64 to f16 and i32 to f16 give 65504). MEASURED in safe and fast math on every
  integer in [-140000, 140000], 2^k - 1, 2^k, 2^k + 1 and powers of two ±1/±3 and midpoints up
  to 2^64, and random u64 values (`tests/sem/test_sem_intrinsics_hw.py::test_i64_to_half_bit_exact`).
  **AIRLean:** `fp.s64_to_half` returns the GPU's value and marks it APPROX. LLVM
  `sitofp i64 to half` gets the same rule; it was not measured separately.

### 4.8 Back-end anomaly: float to bfloat of a uniform value

MEASURED (`anomalies.bf16_uniform_conversion`). The back end sometimes compiles
`fptrunc float %x to bfloat` as a float-to-**half** conversion when `%x` is uniform (a kernel with
no per-thread inputs, or a `constant float&` scalar in some kernels): the stored bfloat holds the
IEEE half bit pattern (1.0 gives `0x3c00` instead of `0x3f80`). The AIR is a plain `fptrunc`. It
reproduces with runtime compilation (Metal 3.1 to 4.0) and with an offline metallib. Whether it
triggers depends on the rest of the kernel (`bfloat(cf)` wrong while `bfloat(cf*2)`,
`bfloat(carr[1])` and a function constant were right; the same line right in another kernel).

**AIRLean:** this is back-end behaviour, not hardware semantics; AIR-level analysis cannot see it
(assumption A-BACK, [architecture.md](architecture.md)). Reproducer: `eval/research/probes/anomalies.py`.

### 4.9 SIMD-group reductions and prefix operations

MEASURED (`tests/sem/test_sem_hw.py::test_simd_reductions_bit_exact`: fp32 and half, full and
partial SIMD-groups, wide dynamic range and ±0 / denormal / NaN lanes):

- **`simd_sum`, `simd_product`, `quad_sum`** are a butterfly over lane distances 1, 2, 4, 8, 16
  (ascending): at each step lane i combines with lane i XOR d; every lane ends with the same value;
  inactive lanes contribute the identity. A descending order does not match.
- **`simd_prefix_exclusive_sum` / `_product`** is a Sklansky (divide-and-conquer) inclusive scan
  shifted by one lane; lane 0 gets the identity (-0.0 for sums). Inclusive = exclusive ⊕ the
  lane's x. `quad_prefix_*` follows the same rule.
- **Flushing.** fp32 results are flushed, including an exclusive result that is just another
  lane's raw input. min / max reductions follow 4.4.

**AIRLean:** `intrinsics._collective_impl` (Lean `Sem/Combine.lean`) implements these orders, so
float reductions match M4 Pro / macOS 27.2 bit-for-bit.

### 4.10 Back-end anomaly: udiv / urem of a constant near 2^32

MEASURED (`anomalies.udiv_constant_dividend`). A 32-bit `C / d` or `C % d` (uint)
whose dividend is a literal C ≥ 2^32 - 128 is wrong for some small divisors, although the AIR is a
plain `udiv i32 C, %d` / `urem`:

- `0xFFFFFFFF / 3` gives 3579139454 (correct: 1431655765). For every C from 2^32 - 128 to
  2^32 - 2, `C / 1`, `C / 2` and `C / 3` give 4294967294, 2147483647 and 3579139454, whatever C is.
- The number of wrong divisors grows as C moves down from 2^32 - 1 (one wrong divisor, 3) to
  2^32 - 128; all wrong divisors are below 362. Constants from 2^32 - 129 down are right.
- The same C loaded from a buffer is right; so are signed `/` and `%` with constant dividends near
  ±2^31 and 16-bit unsigned division.
- 64-bit `C / d` and `C % d` with a 32-bit divisor (`ulong(d)`) and C in the same range are wrong
  too (the back end narrows them to 32 bits). Other 64-bit constants are right.
- A function constant folds like a literal, also at -O0. The back end also folds
  `max(x, 0xFFFFFFFF)` to such a constant.

The threshold is where C rounds to 2^32 as a float, which suggests a float-reciprocal lowering
that uses the rounded constant. **AIRLean:** the interpreter computes the correct quotient and
marks it APPROX when the dividend is in [2^32 - 128, 2^32) (32- or 64-bit) and is not an argument
or a value loaded at run time from a buffer or threadgroup memory, directly or through allocas
(`intrinsics.loaded`: a function constant, or a constant stored in an alloca at -O0, counts as a
constant; `compile.FnCompiler.int_binop`; the constant is `assumptions.UDIV_CONST_WRONG_FROM`). A
finding that indexes or branches on it is at most SUSPECT, and stage D reports a difference there
as SUSPECT. Tests: `tests/symb/test_airsmith.py::test_udiv_of_a_constant_near_2_32_is_approximate`,
`test_udiv_of_a_function_constant_near_2_32_is_approximate`.

---

### 4.11 Random kernels: airsmith (historical)

The retired `airsmith` random-kernel fuzzer generated UB-free MSL kernels from a seed (integer,
float and half arithmetic, min / max / clamp, conversions, gathers, if / else, bounded loops,
threadgroup exchange behind barriers, SIMD shuffles and reductions, quad operations, votes, and
order-independent atomics) and checked two oracles: stage B reports nothing, and stage D confirms
no difference from the GPU on the same AIR. Every back-end deviation found is encoded in
`lean/AIRLean/Sem/ApproxRules.lean`, so any value it touches is compared with a tolerance and
cannot support a CONFIRMED or DEFINITE claim. A program that still differs on the APPROX path
gives only a SUSPECT mismatch, which is the intended outcome.

| Cause | Example seed | Section | Rule |
|---|---|---|---|
| udiv / urem of a constant ≥ 2^32 - 128, also 64-bit and of a dividend the back end folds (`max(x, 0xFFFFFFFF) % d`) | 30, 837, 200502 | 4.10 | APPROX unless the dividend is an argument or loaded at run time |
| fmin tie with an operand folded to a constant | 284 | 4.4 | APPROX on ties with different bits |
| nested fmin / fmax with 0 and 1 compiled to a saturate | 827 | 4.4 | APPROX for NaN, zero, denormal |
| a constant `x` of `clamp` wins the tie with `hi` | 202152 | 4.4 | APPROX on clamp ties unless `x` is a load |
| half(min / max) with a folded inexact constant, in a phi arm, or of an integer select | 1259, 103980, 104156 | 4.1 | folded constants, phi arms, int-to-float of a select |
| fp32 sqrt of a phi of converted halfs; `1.0 / rint(float(h))` | 1516, 100480 | 4.1 | phi, rint and friends count as narrow |
| half `x / c` is `x * half(1 / c)` | 300117 | 4.1 | APPROX unless 1 / c is exact |
| popcount of a computed all-ones value | 1272 | 4.12 | APPROX count |
| `madsat` with a multiplicand the back end knows is 0 | 200027, 200215 | 4.15 | APPROX when a computed multiplicand is 0 |
| an operation with a constant the back end folds to 1, -1 or 0 (`x / c`, `c * x`, `x - c` with `c = fabs(floor(1.0f))`) keeps a denormal `x` unflushed; fp32 arithmetic of constants only folds to an unflushed denormal | 3200, 202058 | 4.3 | APPROX when an operand or the unflushed result is denormal |
| a loop whose exit depends on an APPROX value | 878 | - | a tainted branch taints the registers its region defines |

**Compiler differentials (historical).** The `airsmith` differential mode built one program several
ways and required bit-identical GPU output (`opt`, `fast`, `emi`):

- `opt`: `metal -O0` and `-Os` against the default level, and the source compiled at run time
  (MSL 4.1, fast math off).
- `fast`: `-ffast-math` and run-time fast math against fast math off, only for
  `generate(exact=True)` programs, whose floats are finite multiples of 0.25 passed only through
  operations fast math cannot change. A zero's sign is not compared.
- `emi` (equivalence modulo inputs): the program with random statements under
  `if (kc[j] != 0u)` where `kc` is a buffer of zeros, with its function constants read from `kc`,
  and with the bodies emptied that a coverage-instrumented build never ran.

The kernels come from `generate(more=True)`: bfloat, ulong, uint4 and float4 variables, function
constants, more integer operations, data-dependent loops with `break` and `continue`, while,
do-while and switch, 2D grids up to 1024 threads per threadgroup, ballots and exact float
atomics. Function-constant values stay below 2^32 - 128 (4.10).

A difference is a candidate only after `airsmith.judge`: each build runs three times and must
repeat; stage B must report nothing; for offline builds the interpreter on each build's AIR must
give the same exact bytes; the differing bytes must be exact in the interpreter, and exactly one
build must match it. NaNs compare equal. Differences the interpreter marks APPROX are the known
deviations above; a wrong side that matches the interpreter without fp32 flushing is the
folded-denormal case. The AIRs of `-O0` and the default level can legitimately disagree on
denormals (judge: `not-equivalent`). A GPU-compiler crash is a candidate without these checks.
Two measured deviations get their own `airsmith.judge` verdicts: `known-bf16` (bfloat outputs that
hold IEEE half bit patterns, 4.8) and `known-RS1` (half outputs rounded one step toward zero by the
min / max rule of 4.1).

### 4.12 Back-end anomaly: popcount of a selected all-ones value

MEASURED (`anomalies.popcount_all_ones`): `popcount(c ? 0xFFFFFFFFu : 0u)` gives 16
when c is true, `popcount(c ? -1 : 0)` (int) also 16 and `popcount(c ? ~0ul : 0ul)` 32. Only the
all-ones value is wrong (`c ? 0xFFFFFFFFu : 6u` is right). The AIR is a plain `air.popcount` of
the select (or a phi), so the back end appears to count the bits of the sign-extended condition
at half the width. **AIRLean:** the count of an all-ones value that is not a constant, a load or
an argument is APPROX (`intrinsics._popcount`;
`tests/symb/test_airsmith.py::test_saturate_and_popcount_patterns_are_approximate`).

### 4.13 Integer functions and SIMD votes

MEASURED (`tests/sem/test_sem_int_hw.py`, bit-exact against the interpreter): every MSL integer
function (`abs`, `absdiff`, `addsat`, `subsat`, `hadd`, `rhadd`, `mulhi`, `madhi`, `madsat`,
`clz`, `ctz`, `popcount`, `reverse_bits`, `rotate`, `min`, `max`, `min3`, `max3`, `median3`,
`clamp`, `extract_bits`, `insert_bits`, `/`, `%` with a nonzero divisor) for char to ulong,
signed and unsigned, on all triples of edge values; `mul24` / `mad24`; and `simd_ballot`,
`simd_active_threads_mask`, `simd_is_first`, `simd_any`, `simd_all` in full, partial and
two-SIMD-group threadgroups, uniform and in a divergent branch.

- Where MSL leaves the result undefined the GPU computes the obvious formula: `clamp(x, lo, hi)`
  with lo > hi is `min(max(x, lo), hi)` (that is, hi); `mul24` / `mad24` of operands outside 24
  bits multiply the low 24 bits (sign-extended for int).
- `abs` of an unsigned value is the value.

**AIRLean:** all of these match M4 Pro / macOS 27.2 bit-for-bit; none needs an APPROX rule. The back-end deviations of 4.10,
4.12 and 4.15 need a constant dividend, a selected all-ones value or a known-zero multiplicand,
which these kernels do not have.

### 4.14 nextafter, dot, sincos, all / any

MEASURED, safe and fast math (`tests/sem/test_sem_intrinsics_hw.py`, bit-exact against the
interpreter unless stated):

- **`nextafter(x, y)`** (fp32 and half) steps the bit pattern by one and never flushes:
  `nextafter(0, 1)` is the smallest denormal. A NaN `y` is returned as it is (payload kept), else a
  NaN `x`; `x == y` returns `y` (`nextafter(-0, +0)` is +0).
- **`dot`** of float2/3/4 and half2/3/4 (`air.dot`, also `fast`) is the forward fma chain
  `fma(a[n-1], b[n-1], ... fma(a[1], b[1], a[0] · b[0]))` in the element type; fp32 flushes after
  every step (`dot((2^-70, 2^-63), (2^-60, 2^-63))` is `2^-126`). Exact.
- **Rounding and exact functions** (`floor`, `ceil`, `trunc`, `rint`, `round`, `sign`, `step`,
  `fdim`, `fmod`, `ldexp`, precise `rsqrt` and `sqrt`; fp32 and half): CR, with these rules.
  `round` and `sign` return +0 for a zero result (`round(-0.3)`, `sign(-0)`, `sign` of a negative
  fp32 denormal). `round` returns a NaN as it is, and so does fp32 `ldexp`; half `ldexp` returns
  `0x7e00`. Half `fmod` returns +0 for a zero result unless x is a zero (`fmod(-2.5, -2.5)` is +0,
  `fmod(-0, 1)` is -0); fp32 `fmod` keeps the sign of x. Denormal rules of `ldexp` and `fmod`: 4.3.
- **`fma`** (fp32, half) is CR up to the overflow threshold (`fma(a, b, -1)` with
  `a·b = 2^128 - 2^103` is `FLT_MAX`). `llvm.fmuladd.bf16` (bfloat `a*b + c` in safe math) is an
  fp32 fma rounded to bfloat.
- **`simdgroup_multiply_accumulate`**: fp32 and bfloat results are an fp32 fma chain over k
  ascending from C, flushed at every step and rounded to bfloat once; half results round every
  step to half; fp32 results with half or bfloat inputs are the fp32 chain (4.17).
- **`sincos`** (`air.sincos`, `air.fast_sincos`) returns sin and stores cos; both follow the
  sin / cos accuracy model of 4.6 (APPROX).
- **`all` / `any`** of bool2/3/4 are exact.

### 4.15 Back-end anomaly: madsat with a zero multiplicand

MEASURED, runtime and offline compilation: `madsat(a, b, c)` returns 0 instead of `c`
when the back end knows that `a` or `b` is 0: a literal (`madsat(0u, x, 5u)`), a value it folds
(`madsat(x, c - c, y)`), a product with such a zero (`mul24(0u, x)`), or a value its range
analysis shows is 0. A zero computed at run time (`x / y` with x < y) or loaded is right. Every
lane is wrong, for `uint`, `int`, `ushort`, `short` and their vectors; `uchar`, `char`, `ulong`
and `long` are right. The AIR is a plain `air.mad_sat.{u,s}.i32(0, x, c)`. **AIRLean:** the result
of a 16- or 32-bit `mad_sat` whose multiplicand is 0 and is not a load or an argument is APPROX
(`intrinsics._madsat`;
`tests/symb/test_airsmith.py::test_madsat_with_a_constant_zero_multiplicand_is_approximate`).

### 4.16 Integer division by zero

MEASURED (`results.json` key `intrinsics/int_div_zero`, runtime operands from a buffer; see also `fp.fract_mix_sign`
and `intrinsics.*` for additional math/bit-manipulation edge cases). Integer division and remainder
by zero do not trap and return fixed values:

| Operation | Result |
|---|---|
| `int x / 0` | `-1` for x > 0, `0` for x = 0, `1` for x < 0 (including `INT_MIN`) |
| `int x % 0` | `x` |
| `uint x / 0` | `0xFFFFFFFF` (0 for x = 0) |
| `uint x % 0` | `x` |

**AIRLean:** a division by zero is reported as `div-by-zero` where it executes; its result is not
used to decide later findings. The values explain how such code misbehaves: an index reduced
`% 0` comes back unchanged, so it can still point past the range the modulo was meant to keep it
in.

### 4.17 simdgroup_matrix load and store addresses

MEASURED with `air.simdgroup_matrix_8x8_load` / `_store` whose operands were read from a buffer
(`tests/sem/test_sem_gpu.py::test_simdgroup_matrix_exact`, `test_simdgroup_matrix_signed_origin_exact`).
The intrinsics take `(ptr, <2 x i64> extent, <2 x i64> stride, <2 x i64> origin)`. For
`simdgroup_load(m, p, elements_per_row, origin, transpose)` the front end passes extent
`(elements_per_row, 8)`, stride `(1, elements_per_row)` and origin `(x, y)`; `transpose` swaps the
two parts of each vector.

- **Address.** Element (row, col) is at
  `ptr + (col + origin.0) · stride.0 + (row + origin.1) · stride.1`, in signed 64-bit arithmetic:
  origin -2 reads 2 elements before `ptr`; stride (1, -8) walks the rows backwards.
- **Extent** is ignored: no element is clipped or zeroed, and a store with a narrow extent writes
  all 64 elements.
- **Older form.** `(ptr, i64 elements_per_row, <2 x i64> origin, i1 transpose)` appears in PyTorch
  metallibs built with an older toolchain. Hand-written AIR in this form crashes the current
  back-end compiler, so it was not measured; the interpreter applies the same signed arithmetic.
- **Arithmetic.** `simdgroup_multiply_accumulate(d, a, b, c)` gives
  d[i][j] = fma(a[i][7], b[7][j], ... fma(a[i][0], b[0][j], c[i][j])): a forward chain of fused
  multiply-adds accumulating in fp32 (in half for half results; bfloat results rounded from fp32),
  for float, half, bfloat, half to float and bfloat to float, `simdgroup_multiply` and transposed
  loads too. A reverse chain differs in most elements. MSL has no integer `simdgroup_matrix`.
  (`tests/sem/test_sem_intrinsics_hw.py::test_simdgroup_matrix_mac_bit_exact`)

**AIRLean:** `intrinsics._simdgroup_matrix` sign-extends origin, stride and `elements_per_row` and
ignores the extent. The interpreter computes the forward fma chain (`tensorops.mma8`; Lean
`Combine.mma8`); the witness replay and the taint monitor treat a product as unknown unless given
the GPU's measured tables (`--math`).

---

### 4.18 Metal 4.1 packed numeric formats (FP8, FP4, UE8M0) and MX `matmul2d`

Measured on Apple M4 Pro with Metal 4.1 (`eval/research/probes/packed.py`, `packed.numerics` and
`packed.mx_matmul2d`):

- **FP8 E4M3FN (`metal_fp8_e4m3_format`)**: all 256 `unpack<float>` values match OCP E4M3FN
  bit-for-bit (`0x7f`/`0xff` decode to canonical `0x7fc00000` quiet NaN, `-0.0` sign preserved).
  `pack` with RNE + saturate round-trips all 254 finite values bit-exactly, saturates `±Inf` and
  overflows to `±448.0` (`0x7e`/`0xfe`), and encodes any NaN (including negative NaN with payload)
  as canonical `0x7f`.
- **FP8 E5M2 (`metal_fp8_e5m2_format`)**: all 256 `unpack<float>` values match OCP E5M2
  bit-for-bit (`0x7c`/`0xfc` = `±Inf`, `0x7d..0x7f`/`0xfd..0xff` = `0x7fc00000`). `pack`
  encodes NaN canonically as `0x7e`; `saturation_mode::none` maps overflows and `±Inf` to
  `0x7c`/`0xfc`, while `saturation_mode::saturate` clamps overflows and `±Inf` to `±57344.0`
  (`0x7b`/`0xfb`).
- **FP4 E2M1 (`metal_fp4_e2m1_format`)**: all 16 nibble values match OCP E2M1 bit-for-bit with
  the low nibble holding the even lane and the high nibble holding the odd lane; `pack` RNE +
  saturate round-trips all 16 values, clamps `±Inf`/overflows to `±6.0` (`0x7`/`0xf`), and maps
  NaN to `+0.0` (`0x0`).
- **UE8M0 scales and MX `matmul2d` (`tensor_blockwise<tensor_plane_scales, ..., 32, 1>`)**:
  for scale bytes `e` in `1..254`, `matmul2d` applies `2^(e - 127)` bit-exactly; `e = 0`
  (`2^-127`, subnormal in fp32) flushes to `0.0` under FTZ; `e = 255` (`0xff`) behaves as `+Inf`
  (`0x7f800000`) on a nonzero block dot product and `qNaN` (`0x7fc00000`) on a zero block dot
  product (`0 * Inf`; in Lean's `Sem/PackedFloat.lean`, `PackedFloat.fp8UE8M0ToF32` — called from
  `Sem/Tensor.lean` — returns `qNaN` for `e = 255`, and all `_v2`/`_v3` packed/scaled `matmul2d`
  runs stay conservatively `APPROX`).
  Multi-block (`K = 64`) MX `matmul2d` is deterministic across runs; FP4 `e2m1 x e2m1 -> float` is
  bit-exact (`0` ULP vs exact `float64` rounded to `float32`), while FP8 (`e4m3 x e4m3`,
  `e5m2 x e5m2`, `half x e4m3`) differs from exact `float64` rounded to `float32` by up to
  `21..2144` ULP and is treated as approximate in the evaluator.

## 5. Atomics

| Fact | Tag | Evidence |
|---|---|---|
| Device `atomic_float` fetch_add: each add is an fp32 RNE add with FTZ (sequential adds bit-equal; a denormal addend is flushed). The order across threads is nondeterministic: repeated runs give different sums. | MEASURED | `atomics` (`float_add`) |
| Device `atomic_float` compare-exchange compares raw IEEE bit patterns (`+0.0` ≠ `-0.0`, NaN payloads compared bitwise). | MEASURED | `atomics.float_cmpxchg` |
| Single device float atomic adds and subs are the fp32 add / sub with FTZ in fast and in safe math. | MEASURED (one-off) | |
| `threadgroup atomic_float` does not compile; MSL makes atomic_float device-only. | MEASURED, DOCUMENTED | |
| `atomic_ulong`: `atomic_max_explicit` / `atomic_min_explicit` compile and are correct on M4 Pro (Apple9); `fetch_add` on `atomic_ulong` does not compile. | MEASURED | `atomics` (`atomics64`) |
| No float operation exists in the AGX atomic opcode enum, and Vulkan int64 atomics are off. | REVERSE-ENGINEERED (Mesa `agx_opcodes.py`, honeykrisp) | |
| PyTorch emulates 1- and 2-byte and half / bfloat atomics with a CAS loop on the containing 32-bit word, and int64 add as two 32-bit adds with carry, which is **not atomic as a whole**. | REVERSE-ENGINEERED (`c10/metal/atomic.h`) | |

**AIRLean:**

- The GPU nondeterminism check (stage A) excludes kernels with atomics, since float atomic sums
  differ from run to run.
- The interpreter's float atomic add and sub are the fp32 add with FTZ whatever the math mode
  (`intrinsics._float_add`).
- PyTorch-style two-word int64 atomic adds on one location by two threads are SUSPECT
  `atomic64-emulation`.

## 6. Limits

| Fact | Tag | Evidence |
|---|---|---|
| On the measured Apple M4 Pro (macOS 27.2, 48 GB unified memory; `recommendedMaxWorkingSetSize` ≈ 37.4 GiB), `maxThreadsPerThreadgroup` is 1024 (each dimension 1024); `maxThreadgroupMemoryLength` is 32,768; `maxBufferLength` is 28.08 GiB (`30,150,672,384` bytes); families Apple1-9; Metal 4 supported. | MEASURED, DOCUMENTED (Feature Set Tables) | `limits` (`device`) |
| A grid whose **x dimension exceeds 2^32 threads wraps modulo 2^32**: only ((N·T) mod 2^32)/T threadgroups execute, with no error (2^26+3 groups of 64 ran 3; 2^22+1 groups of 1024 ran 1; `dispatchThreads(2^32+64)` ran 1). A 2D grid with more than 2^32 threads in total but each dimension below 2^32 ran completely. | MEASURED (cf. MLX #4624, #4717) | `limits` (`grid`) |
| `setThreadgroupMemoryLength(32784)` (over 32 KiB) runs without error when the API validation layer is off. | MEASURED | `limits` (`threadgroup_memory`) |
| Threads per threadgroup above the pipeline's `maxTotalThreadsPerThreadgroup` (512 on a pipeline built with a limit of 256) or above 1024 ((64,32,1), (1025,1,1)) **skip the dispatch silently**: no thread runs, the command buffer completes with status Completed and no error. | MEASURED | `hazards.limits` |
| Dynamic threadgroup memory up to 64 KiB is fully usable; at 96 KiB (24,576 `uint32` words) and 128 KiB (32,768 words), 16,384 words read back wrong per threadgroup, with no error. 16 KiB static + up to 24 KiB dynamic works. | MEASURED | `hazards.limits` |
| Wild device stores and loads (an unmapped high address, the null page) complete with status Completed and no command-buffer error, also with the Metal API and shader validation variables set. No deterministic way to make a command buffer fail with `MTLCommandBufferStatusError` was found (a GPU timeout is the remaining candidate). | MEASURED | `hazards.gpu_error` |
| An unbound `[[buffer(k)]]` index in a fresh command buffer passes pointer `0x0` (loads return `0`, stores are dropped, status Completed), **but** in a second compute encoder of the **same** command buffer after an earlier encoder bound a buffer at index `k`, leaving index `k` unbound leaks that earlier encoder's buffer address and live bytes (so `p != nullptr` evaluates true). Explicit `setBuffer:nil` clears the slot to `0x0`, and a new command buffer starts at `0x0`. Under `MTL_DEBUG_LAYER=1`, Metal emits the API-validation error `Compute Function(<name>): missing Buffer binding at index <k> for <arg>.` for both unbound and `setBuffer:nil` bindings. | MEASURED | `oob.unbound_buffer` |

**AIRLean:**

- A grid axis with more than 2^32 threads is a `launch-limit` finding (rule `grid-axis-wrap`)
  stating how many threadgroups run along that axis (`pipeline.check_launch`; Lean decides the
  lost axes, `lean/AIRLean/Verdict/Select.lean`). DEFINITE: the effect is deterministic and
  silent.
- Threads per threadgroup over the limit are a DEFINITE `launch-limit` (CONFIRMED by a sentinel
  replay); threadgroup memory over 32 KiB is SUSPECT up to 64 KiB and DEFINITE above
  (`airlean/hazard/launch.py`, tiers in `lean/AIRLean/Hazard/HazardRules.lean`).

**Ordering between dispatches** (`hazards.ordering`, 50 runs each: a slow writer kernel, then a
reader of the same buffer; "stale" means the reader saw the old value):

| Setup | tracked | untracked |
|---|---|---|
| one concurrent compute encoder, no barrier | 50/50 stale | 50/50 stale |
| ... + `memoryBarrierWithScope:` buffers, or textures only | 0 | 0 |
| ... + `memoryBarrierWithResources:` on the buffer, or on another buffer only | 0 | 0 |
| one serial compute encoder | 0 | 0 |
| two encoders of one command buffer, with or without a fence; two concurrent encoders | 0 | 0 |
| two command buffers of one queue, no synchronisation | 0 | 50/50 stale |
| ... + `encodeSignalEvent` / `encodeWaitForEvent` | 0 | 0 |
| two queues, no synchronisation | **1/50 stale** | 50/50 stale |

The other two directions (`hazards.ordering_war`: a slow reader, then a fast writer;
`hazards.ordering_waw`: a slow writer, then a fast writer) overlap in the same rows, and every
ordered setup gave 0. So: hazard tracking does not order dispatches inside a concurrent encoder;
every memory barrier acted as a full barrier on M4 Pro (the spec guarantees only the scope or
resources named); encoder boundaries inside one command buffer serialised the work even without a
fence (not guaranteed by the spec); untracked buffers are not ordered across command buffers or
queues, and tracked buffers are not reliably ordered across queues.

**Blits against dispatches** (probe `hazards.ordering_blits`, not in the committed results; 50
runs each; a fill or copy of x and a compute pass in two command buffers, no synchronisation).
"Blit second": a slow pass reads or writes x, then the blit copies or fills it. "Blit first": a
slow pass on another buffer, then the blit, then the other command buffer's fast pass on x.

| Setup | blit second, tracked | blit second, untracked | blit first, tracked | blit first, untracked |
|---|---|---|---|---|
| two command buffers of one queue | 0 | 50/50 | 0 | 0 |
| two queues | 1-5/50 | 50/50 | 50/50 | 47-50/50 |

A blit overlaps a dispatch of an earlier command buffer or another queue as a dispatch does, but
a dispatch of a later command buffer of the same queue never overtook a blit ahead of it.

**Tracked buffers order whole passes** (`hazards.tracked_pass_edge`, 50 runs each). Two command
buffers of one queue, no synchronisation: the first slowly writes an untracked buffer U, the
second reads U, and both bind a tracked buffer T. U was never stale when either side wrote T, or
when the first bound T at a non-`const` argument without writing it. U was stale in almost every
run when both bound T only at `const` arguments, or when the first bound another tracked buffer.
So the dependency follows the declared access of the binding, not the bytes written, and it
orders every dispatch of both passes.

**Indirect command buffer commands** (`hazards.ordering_icb`, 50 runs each, tracked and untracked
alike, in all three directions). One encoder runs indirect command buffer commands (I,
`concurrentDispatchThreads`, no `setBarrier` unless said) and ordinary dispatches (D); the first
operation is slow, the last fast. Adjacent I's run in one `executeCommandsInBuffer:withRange:`
call, `I|I` in two.

| Sequence | concurrent encoder | serial encoder |
|---|---|---|
| II (one execute call) | 50/50 | **50/50** |
| II, the second command with `setBarrier` | 0 | 0 |
| I\|I (two execute calls) | 50/50 | 0 |
| ID, IDI, IID | 49-50/50 | 0 |
| DI, DID, DII | 0 | 0 |

Commands of one execute call run concurrently even in a serial encoder unless `setBarrier`
orders them. In a concurrent encoder an ICB command overlaps everything encoded after it, but
nothing encoded after an ICB command that follows an ordinary dispatch overlapped that dispatch.

**Metal 4 ordering** (`hazards.ordering_mtl4`, 50 runs each on M4 Pro, RAW / WAR / WAW, using
default tracked `MTLBuffer`s — Metal 4 performs no automatic hazard tracking):

| Setup | RAW | WAR | WAW |
|---|---|---|---|
| one `MTL4ComputeCommandEncoder`, no barrier | 50/50 | 50/50 | 50/50 |
| ... + `barrierAfterEncoderStages:` with `vis = None` (`0`) or `Device` (`1`) | 0 | 0 | 0 |
| two Metal 4 encoders of one command buffer, no barrier/fence | 50/50 | 50/50 | 50/50 |
| ... + consumer `q_barrier` with `vis = None` (`0`) | 0 | 0 | 0 |
| ... + consumer/producer `q_barrier` (`vis = Device`) or fence | 0 | 0 | 0 |
| two Metal 4 command buffers of one queue (separate or same commit), no barrier | 50/50 | 49–50/50 | 50/50 |
| ... + consumer or producer `q_barrier` (`vis = Device`) | 0 | 0 | 0 |
| two Metal 4 command queues, no event | 50/50 | 50/50 | 50/50 |
| ... + `signalEvent` / `waitForEvent` on the queues | 0 | 0 | 0 |

Unlike Metal 3, Metal 4 encoders of one command buffer overlap (50/50 in all three directions), and
default tracked buffers do not serialise command buffers on one queue or across queues. Both
intra-encoder and queue barriers with `MTL4VisibilityOptionNone` (`vis = 0`) never overlapped on
M4 Pro (0/50) even though the spec does not guarantee memory visibility.

**AIRLean:** `airlean/hazard/` reports an unordered conflicting pair (`dispatch-race`) DEFINITE
only for the relations observed to overlap here (a concurrent encoder without a barrier; two
Metal 4 compute encoders of one command buffer without a queue barrier or fence, relation
`cross-encoder-mtl4`; untracked buffers or Metal 4 dispatches across command buffers or queues),
in all three directions (write-after-read and write-after-write-only pairs carry rule
`dispatch-race-war-waw`, preview). Lean decides the tier (`airlean-bin`'s `hazardcheck` subcommand; the measured relation is
a named hypothesis in `lean/AIRLean/Hazard/HazardRules.lean`). Metal 4 pairs with a `vis = 0`/partial
barrier or partial Metal 4 fence (`partialMtl4Fence`), Metal 4 blits or ICBs, mixed Metal 3/4
pairs, and Metal 3 cross-CB/queue pairs in a process with a Metal 4 queue stay SUSPECT.

- A blit pair is DEFINITE only where blits overlapped: not when the blit's command buffer is ahead
  of the dispatch's in one queue, and never for two blits.
- In a concurrent encoder a pair whose earlier operation is an ICB command can be DEFINITE; a pair
  whose earlier operation is an ordinary dispatch followed by an ICB command stays SUSPECT. In a
  serial encoder, commands of one execute call without a `setBarrier` between them are unordered
  (relation `icb-call`) and commands of separate calls are ordered; a recording without the
  `icb_call` field takes every serial pair as ordered (a missed race, never a false one)
  ([architecture.md](architecture.md)).
- The bindings of ICB commands get GPU copies before the call, unordered with the call's other
  commands. A range the GPU writes (`executeCommandsInBuffer:indirectBuffer:`) is copied right
  before the call: in a serial encoder that copy holds the range the call read (rows DI and ID);
  in a concurrent encoder only when no dispatch since the last barrier could overlap it. Commands
  a kernel encodes into an ICB cannot be read back (`MTLIndirectComputeCommand` has no public
  getters), so they stay "cannot check".
- Partial barriers and two encoders without a fence stay SUSPECT. Two passes of one queue that
  bind the same tracked `MTLBuffer`, one of them at an argument not declared read-only, are
  ordered. Tracked buffers across queues are never taken as ordered by their tracking: such a pair
  is SUSPECT (1/50 is too rare for DEFINITE).

## 7. Metal 4 tensor ops (`matmul2d`, `convolution2d`, `cooperative_tensor`)

MEASURED (probe `tensor`; `tests/sem/test_sem_tensor_hw.py`, `tests/sem/test_sem_conv.py`).

**Interface (AIR).** The `MetalPerformancePrimitives` headers lower to external functions
(`section "air.externally_defined"`) that the driver links:

- `__tensorops_impl_matmul2d_op_run_cooperative_<L>_<R>_<D>[_v2|_v3]` (for example
  `dv_f16_dv_f16_f32`; a cooperative input has no `dv`/`tg` prefix; `_v3` is Xcode 27.3's ABI). Arguments:
  - `desc*`: a 20-byte struct (int m, n, k; bool transpose_left, transpose_right,
    relaxed_precision; int mode, 0 multiply, 1 multiply_accumulate). A dynamic k is -1 (PyTorch
    2.15) or 2^31-1 (current toolchain);
  - `left*`, then for a tensor operand its descriptor kind (2, inline); the `_v2`/`_v3` forms add scale
    type, two scale block sizes and two static extents (0, 0, 0, -1, -1 when unused);
  - `right*` with the same fields;
  - `destination*` (cooperative tensor storage, thread address space);
  - `threads`.
- Tensor descriptors: `air.get_descriptor_size_tensor(rank, 4)` sizes a thread-memory handle;
  `air.init_strided_private_tensor.{i8,i16,i32,i64}.{global,local,constant,private}(handle, rank,
  base, extents[], strides[], element type)` fills it (three more arguments, null / 0 / -1, on the
  current toolchain); `air.get_extent_private_tensor.*`, `air.slice_private_tensor_private_tensor.*`,
  and `air.get_data_pointer_private_tensor` read it. Extents and strides are innermost first, in
  elements; element type codes (`Tensor.ofCode`) map 0 f32, 1 f16, 2 bf16, 3 i8, 4 u8, 5 i16, 6
  u16, 7 i32, 8 u32, plus sub-byte integer codes (16 int2b, 17 uint2b, 20 int4b, 21 uint4b) and
  packed FP8/FP4/UE8M0 codes in Metal 4.1 `_v2`/`_v3` descriptors.
- Cooperative tensor helpers `__tensorops_impl_matmul2d_op_cooperative_tensor_{init,
  num_elements, data_size, is_valid_element, get_coordinate, get_element_pointer, load_dv_<T>,
  store_dv_<T>}` take the operand index (0 left, 1 right, 2 destination), m, n, k, the three flags
  and mode first, then the storage, and the element types of all three operands as MPP data type
  codes (`Tensor.ofMpp`: float bits | `0x10000000`, signed integer bits | `0x20000000`, unsigned
  8/16/32-bit integer bits | `0x30000000` / `0x40000000`, bfloat `0x90000010`, and Metal 4.1
  `UE8M0` `0x50000008` — FP8/FP4 codes live in `Tensor.ofCode`).

**Fragment layout (cooperative tensors)**, measured on every operand (left M×K, right K×N,
destination M×N), 1-8 SIMD-groups, f32 / f16 / bf16 / i8 / i32:

- Within each 8×8 block, lane l owns the **horizontally adjacent pair** (row, col) and
  (row, col+1), with `qid = l/4`, `row = (qid & 4) + (l/2) % 4`, `col = (qid & 2)·2 + (l % 2)·2`:
  the `simdgroup_matrix` 8×8 fragment MLX `mma.h` uses. (Rigel, arXiv 2606.12765, describes
  vertically adjacent rows on M4 Max; on M4 Pro the pairs are horizontal.)
- The SIMD-groups of the scope form a grid over the blocks: SIMD-group s = (s / gc, s % gc) owns
  the blocks whose block row and column are congruent to it modulo the grid (gr, gc). Element i of
  a thread walks its block columns fastest, then block rows, two elements per block. The grid
  depends on the shape (64×32 on 4 SIMD-groups is (2, 2), 64×16 on 4 is (4, 1), ...); no simple
  rule fits all measured shapes (`GRIDS` in `tests/sem_ref/tensorops.py`).
- Every element is valid. `get_multidimensional_index` gives (col, row), or (row, col) for a
  transposed left or right operand; the layout does not change with transposition.

**Numerics.** Measured bit-exact on M4 Pro for `f32×f32→f32` (static and dynamic K),
`f16×f16→f32` and `→f16`, `bf16×bf16→f32` and `→bf16`, mixed float/half/bfloat→`f32`
(`f32×f16`, `f16×f32`, `f32×bf16`, `bf16×f32`, `f16×bf16`, `bf16×f16`), with `relaxed_precision`
false and true (identical), and `i8×i8→i32` / `u8×u8→i32` (plus `u8×i8→i32` / `i8×u8→i32` in
`convExact`; see `exactTypes` / `convExact` in `lean/AIRLean/Sem/Tensor.lean`):

- The result is a sequential fma accumulation over k = 0..K-1 from
  `mode == multiply_accumulate ? C : 0`, in fp32, rounded once to the destination type; it is
  deterministic across runs and matches neither exact rounding, unfused mul+add nor K-chunked sums.
- fp32 denormals are flushed (inputs, accumulator, each step); half denormals convert exactly; a
  NaN result is 0x7fc00000; infinities propagate as in IEEE.
- i8×i8→i32 is the exact integer sum (mod 2^32).
- Operand elements outside a tensor's extents count as 0 and are not read; `store` writes only
  inside the destination's extents and `load` gives 0 outside them.

**Launch contract** (header `MPPTensorOpsMatMul2d.h`): it is UB if the number of SIMD-groups
dispatched does not match the operation's `execution_simdgroups<N>`, or if not every thread of the
execution scope enters the operation. The AIR passes N × the SIMD width as the last argument of the
run. The interpreter reports `launch-limit` (rule `tensor-op-scope`) for the first and
`barrier-divergence` (rule `tensor-op-uniform`) for the second, and stops the launch. A
threadgroup that is not a multiple of the SIMD width is not judged.

**Use on M4.** As of MLX 0.32.4, MLX dispatches its tensor-op (`*_nax`) kernels only on GPU
generation 17 and later (M5); on M4 it uses `simdgroup_matrix` kernels. PyTorch 2.15 uses tensor
ops on M4: its MPP
kernels (SDPA prefill, `grouped_mm`, `_int_mm`, scaled_mm, conv1d / conv3d, linalg) need only
macOS 26.2+ and Metal 4.

**`convolution2d`.** MetalPerformancePrimitives on this SDK has only `matmul2d` and
`convolution2d`. Measured with 15 kernels, random extent, stride and offset cases, and PyTorch
2.15's `conv3d_mpp_*` kernels, all bit-exact against the interpreter (`tests/sem/test_sem_conv.py`).

- AIR: `__tensorops_impl_convolution2d_op_run_<k>_<A>_<k>_<W>_<k>_<D>(desc*, activation*, kind,
  weights*, kind, destination*, kind, threads, int2* offsets)` into a device or threadgroup tensor,
  `..._run_cooperative_<k>_<A>_<k>_<W>_<D>(desc*, activation*, kind, weights*, kind, storage*,
  threads, offsets*)` into a cooperative destination, and the helpers
  `__tensorops_impl_conv2d_cooperative_destination_{data_size, tensor_init, tensor_num_elements,
  tensor_elements, tensor_get_coordinate, tensor_is_valid_element, tensor_copy, tensor_move,
  tensor_destory}` and `__tensorops_impl_convolution2d_op_cooperative_destination_tensor_{load,
  store}_<k>_<T>`. The descriptor is 76 bytes: destination (O, W, H, N) and source (C, W, H, N)
  dimensions (-1: the tensor's extent), kernel (x, y), activation layout (0 NHWC), weights layout
  (0 HWIO), strides, dilations, groups (1), relaxed precision, mode. Tensors are rank 4, innermost
  first: activation (c, x, y, n), weights (o, i, kx, ky), destination (o, x, y, n). The scope is
  the whole threadgroup.
- Output (n, y, x, o) is a sequential fp32 fma over ky, kx, c (in that order) of activation
  (n, y·stride_y + ky·dil_y + off_y - ⌊KY/2⌋·dil_y, ...) times weight (ky, kx, c, o), with the
  flushing, NaN and rounding of `matmul2d`; integer types sum exactly. A cooperative destination
  accumulates from C; a tensor destination adds C at the end (fp32 fma by 1). Padding taps count:
  their weight is read and 0·inf is NaN. `relaxed_precision` changes nothing measured.
- Footprint: an activation position outside min(source dimension, extent) in x, y and c counts as
  0 and is not read; weights are read at their strides whatever their ky, kx and i extents, and o
  past the weight extent counts as 0; every batch n < N is read, and a batch past the activation's
  extent is read from the element after the tensor's last one. Cooperative `load` / `store` move
  the valid elements inside the tensor's o, x, y extents, at any batch.
- Cooperative destination layout: positions are grouped in 8-position blocks of pw × ph pixels
  (pw the largest power of two ≤ min(W, 8)), the rows of a `simdgroup_matrix` fragment whose
  columns are 8 output channels; the SIMD-groups tile the blocks round-robin (`conv_layout` in
  `tests/sem_ref/tensorops.py`, which matches every measured shape and SIMD-group count).
- Writes outside the destination: a run into a tensor writes whole
  tiles when a SIMD-group holds positions both inside and outside W × H (5 × 3, 7 × 7, 14 × 14
  outputs), so a packed destination of exactly the operation's size gets wrong values in valid
  positions; a cooperative `store` from a SIMD-group that holds no position inside W × H writes
  its invalid elements past the tensor; a run into a tensor narrower, shorter or with fewer
  batches than the operation writes past it. The interpreter reports each as a SUSPECT
  `oob-write` (Apple code) and stops the launch.
- Stops (not modelled): a cooperative `load` when a SIMD-group holds no position inside W × H; a
  SIMD-group count that is not a power of two; `get_element_index`; a rank-1 `load`.

**AIRLean** (`tests/sem_ref/tensorops.py`; the Lean finder runs `matmul2d`, `convolution2d`,
tensor descriptors, slices, element pointers, and element loads/stores via `Sem/Tensor.lean`).
Descriptors live in their thread-memory handle as ordinary data (supporting signed/unsigned
`i8`/`i16`/`i32`/`i64` index types, `global`/`local`/`constant`/`private` address spaces,
null-argument copy/conversion slices, and multi-plane blockwise scale descriptors), and tensor
reads, writes, and element pointers go through the ordinary load and store checks, so a
descriptor or slice whose accesses run past its backing buffer gives a `DEFINITE` OOB or race
finding. A run is a collective of its scope (a SIMD-group for N = 1, the threadgroup otherwise)
that applies the numerics and layouts above. Values are exact for the M4 Pro-verified type
combinations (`exactTypes` / `convExact` in `lean/AIRLean/Sem/Tensor.lean`); non-cooperative
`matmul2d` destinations, `_v2` FP8/FP4/UE8M0 scale arguments, shapes whose SIMD-group grid was
not measured, NAX cooperative layouts, other type combinations, and K that differs between A and B
are modelled conservatively with `APPROX` values (keeping value-dependent faults `SUSPECT` /
"cannot check"). Every finding of a launch that uses tensor operations has source `tensor-op`
(graduated out of `--preview`; `airlean-bin`'s `airlean-check` subcommand replays `matmul2d`,
`convolution2d`, slices, element pointers, `tensor-op-scope` and `tensor-op-uniform`), while
stage D conservatively caps its mismatches. Not modelled (the launch stops as unsupported):
cooperative inputs over more than one SIMD-group, older `cooperative_destination_tensor_*` helper
forms, and tensors of rank other than 2 in a `matmul2d` run (except rank-1 dynamic-`k` fallback
paths handled conservatively in `Sem/Tensor.lean`).

### 7.1 NAX (Apple10/Apple11) layout probe and promotion checklist

On Neural Accelerator GPUs (`Apple10` M5 Pro, `Apple11` M6), `tensor_nax` is `true` and
low-precision `matmul2d` / `convolution2d` paths use 16×16 NAX cooperative tiles (`fragNax`:
`q = lane >> 2`, `fr = (q & 4) + ((lane >> 1) % 4)`, `fc = (q & 2) * 4 + (lane & 1) * 4`, with
`dr ∈ {0, 8}` and `dc ∈ {0..3}` per 16×16 block; `simdgroup_matrix_mapping_fraction` = `0.25` vs
`1.0`), while any path with an `f32` input (`f32×f32→f32`, `f32×f16→f32`, `f16×f32→f32`,
`f32×bf16→f32`, `bf16×f32→f32`) keeps Apple9's 8×8 `simdgroup_matrix` layout (`1.0`).

- **Apple M5 Pro (`Apple10`, macOS 27.3):** measured 100% bit-exact on `26C91` across all 27
  `cooperative_tensor` shape/grid cases (including idle SIMD groups on `64×32` over `8` SIMD groups
  where grid `(2, 4)` gives `capacity = 16` with SIMD groups `2, 3, 6, 7` holding `0` valid
  elements), all 13/13 `matmul2d` destination dtype triples (`f16`/`bf16`/`i8`/`u8` → 16×16 NAX;
  any `f32` input → 8×8), cooperative left/right inputs (`op = 0, 1`, 10/10 cases matching the same
  16×16 NAX vs `f32` 8×8 rule), Metal 4.1 FP8/FP4 (`fp8e4m3`, `fp8e5m2`, `fp4e2m1` → `f32`, 6/6
  cases → 16×16 NAX), all 10 `convolution2d` shape/grid cases (`pw = 2 ^ log2(min W 16)`,
  `ph = 16 / pw`, `dr ∈ {0, 8}`, 16-channel tiles), and all 9/9 `convolution2d` dtype triples
  (`f16`/`bf16`/`i8`/`u8` → 16×16 NAX; `f32×f32→f32` → 8×8). `lean/AIRLean/Sem/Tensor.lean`
  implements `layoutNax` and `convLayoutNax` (with injectivity proved in `Sem/TensorProof.lean`),
  verified against live M5 Pro GPU execution via `diffexec.lean_run` (44/44 `matmul2d` and
  `convolution2d` cases, 0 mismatches), and both `apple-m5-pro-macos-27.3-26c62.json` and
  `apple-m5-pro-macos-27.3-26c91.json` have `nax_coop_tensor_layout_verified: true` and
  `nax_conv2d_layout_verified: true`. Unmeasured mixed packed inputs and packed cooperative inputs
  remain fail-closed (`LayoutMode.unmeasuredNax` → `APPROX`).
- **Apple M6 (`Apple11`) and unprofiled NAX chips:** `apple-m6-macos-27.2-26b123.json` keeps
  `nax_coop_tensor_layout_verified: false` and `nax_conv2d_layout_verified: false` until M6
  hardware is dumped with the probe below.

**Portable NAX probe command** (run directly on an Apple10/Apple11 Mac):

```bash
.venv/bin/python eval/research/probes/tensor.py --nax -o /tmp/nax_tensor_probe.json
```

Useful flags:

- `--dry-run`: prints detected host GPU metadata and the planned `matmul2d` / `convolution2d`
  case matrix without dispatching GPU kernels.
- `--only coop|conv2d`: runs only the `cooperative_tensor` (`matmul2d`) or `convolution2d`
  subset.
- `--full-dump`: includes every thread's full coordinate list (default output records all 32
  lanes of SIMD-group 0 plus lane 0 of every SIMD-group and deduced block grids).
- `--force`: runs the probe shaders on a non-NAX Mac (Apple7/8/9) for baseline cross-checking;
  without `--force`, non-NAX Macs exit `0` with `"status": "skipped_non_nax"`.

**Expected JSON output** (`schema_version: 1`, `probe: "nax_tensor_layout"`):

- `host`: detected `chip`, `family`, `family_number`, `macos`, `os_build`, `is_nax`,
  `metal_available`.
- `cooperative_tensor`: dumps `(R, C, nsg, lane, elem_idx) -> (row, col)` across 27 cases
  spanning square and rectangular shapes (`16x16`, `16x32`, `32x16`, `32x32`, `32x64`, `64x32`,
  `64x64`, `16x64`, `64x16`, `64x128`, `128x64`) and `nsg ∈ {1, 2, 4, 8}` for `f16×f16→f32`
  (plus `f32`/`bf16` cross-checks). `cooperative_tensor.summary` reports `all_invariants_ok`,
  `tile_16x16_periodic_all_f16`, `base_tile_16x16_f16` (the 32-lane 16×16 fragment map),
  `deduced_sg_grids_16x16`, `simdgroup_matrix_mapping_fraction_f16_16x16`, and
  `lean_table_ready`.
- `convolution2d`: dumps `(o, x, y, n, valid)` and verifies element values and `cT.store`
  across 10 cases spanning aligned, ragged (`8x5x3x1`), multi-batch (`N=2`), and
  `nsg ∈ {1, 2, 4, 8}`.
  `convolution2d.summary` reports `all_invariants_ok`, `apple9_conv_layout_match_min`, and
  `lean_table_ready`.
- `profile_hooks_recommendation`: always keeps `nax_coop_tensor_layout_verified` and
  `nax_conv2d_layout_verified` set to `false` until the promotion checklist below is completed.

**Promotion checklist (once measured on M5/M6 hardware):**

1. Capture the JSON dump on the target M5/M6 machine with
   `.venv/bin/python eval/research/probes/tensor.py --nax --full-dump -o /tmp/nax_tensor_probe.json`
   and confirm `status == "ok"`, `cooperative_tensor.summary.all_invariants_ok == true`, and
   `convolution2d.summary.all_invariants_ok == true`.
2. Encode the measured NAX 16×16 fragment mapping (`base_tile_16x16_f16`) and SIMD-group grid
   table (`deduced_sg_grids_16x16`), and/or the measured NAX `convolution2d` cooperative
   destination mapping, in `lean/AIRLean/Sem/Tensor.lean` (gated behind explicit NAX-verified
   profile flags so unverified shapes and unprofiled chips stay `APPROX`).
3. Run `airlean-test native-suite`, `tests/test_lean.py`, and GPU verification on the
   M5/M6 machine with 0 mismatches and 0 false positives.
4. Set `nax_coop_tensor_layout_verified: true` and/or `nax_conv2d_layout_verified: true` only in
   the measured `airlean/profiles/<slug>.json` profile(s) (never when `tensor_nax` is
   `false`), then regenerate `lean/AIRLean/Verdict/HwProfiles.lean` and `docs/compat.md` via
   `.venv/bin/python scripts/sync_hw_profiles.py`.
5. Rebuild Lean and verify all gates:
   `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean && cd ..`,
   `python3 scripts/lean_forbidden.py lean`,
   `.venv/bin/python scripts/sync_hw_profiles.py --check`, and the full pytest suite.

## 8. Textures

| Fact | Tag | Evidence |
|---|---|---|
| MLX (0.32.4 and a head build) contains **no** texture types or texture intrinsics in its AIR. | MEASURED (one-off grep of the disassembled AIR) | |
| PyTorch's embedded Metal libraries reference no `air.read_texture` / `air.write_texture` / `air.sample_texture`; texture use in PyTorch MPS comes from Apple's MPS / MPSGraph kernels. | MEASURED (one-off string scan of PyTorch 2.9.1) | |
| Out-of-range texture accesses are defined since MSL 2.2: a write is ignored, a read returns 0 with alpha 0 for a format with alpha and alpha 1 otherwise. | DOCUMENTED (MSL 2.2 to 4.1) | |
| For a texture made from a buffer, writes past the width (into the row padding), past the height and at mip level 1 change no byte; reads there return (0, 0, 0, 1) for R32Float and RG32Float and (0, 0, 0, 0) for RGBA32Float; shader validation reports none of them. | MEASURED (one-off) | |
| `read` / `write` conversions for the 36 formats R, RG, RGBA × 8/16-bit unorm, snorm, uint, sint, 16-bit float, 32-bit uint, sint, float, with every shader type the format allows, safe and fast math: unorm / snorm read c / (2^n - 1) or max(c / (2^(n-1) - 1), -1) rounded once to the shader type; writes map NaN to 0, clamp to [0, 1] / [-1, 1] and round(x · max) of the exact product, ties to even; 8- and 16-bit integer writes saturate; float32 to R16Float rounds **toward zero**, finite overflow gives 65504, inf stays inf, NaN gives 0x7e00; half read as float32 and float32 written from half drop NaN payloads (0x7fc00000), float32 read as half gives 0x7e00 for NaN and rounds to nearest even otherwise; same-width floats keep their bits. Channels a format lacks read as 0, alpha as 1. | MEASURED | Exhaustive 8-/16-bit texel, half, and float32 boundary GPU checks |

**AIRLean** (`lean/AIRLean/Sem/Texture.lean` for the finder and `lean/AIRLean/Check/Texture.lean`
for the replay). Modelled: `read`, `write`, texture atomics, the size
queries, `is_null_texture` and `fence` of 1D, 1D array, 2D, 2D array, 3D, buffer, cube, cube
array, and multisample textures in the formats above plus sRGB, BGRA, packed, and depth formats
(only 2D textures can be made from a buffer, so only they were checked on the GPU for buffer
aliasing; unmodelled compressed formats or Metal 4 argument-table textures stop or stay
approximate/tainted).

- Contents are known only for a 2D texture made from a buffer the launch also binds as a buffer
  argument: its texels are those bytes, row-linear. The recorder copies no other texture, so reads
  of it are tainted. A read of a texel this launch changed is tainted too, and a texture write
  taints its bytes for plain loads.
- An out-of-range coordinate, mip level or slice is a SUSPECT `oob-read` / `oob-write` (defined
  behaviour, not UB); the read value is tainted. `sample` and `gather` are APPROX: filtering and
  sampler state are not modelled.
- Intra-threadgroup texture accesses participate in race detection (`race-texture`, `Sem/Finder.lean`,
  `Check/Replay.lean`, and `Check/Texture.lean`, DEFINITE when inputs are exact and witness-replayed).
  The stage B finder, the taint monitor and the witness replay take launches with textures bound
  ([lean.md](lean.md#suspect-by-design), [lean.md#not-done](lean.md#not-done)).

---

## 9. What the interpreter models, and the tests that check it

| Rule | Section | Lean module (`lean/AIRLean/`) | Verification |
|---|---|---|---|
| fmin / fmax, clamp, fmax3 / fmin3, saturate, fmedian3 ties and flushing | 4.4 | `Sem/Float.lean`, `Sem/FloatProofApple.lean`, `Sem/Concrete.lean` | `airlean-test native-suite`, `airlean-test floatcheck` |
| fabs / copysign as sign-bit operations (no flush, payload kept) | 4.3, 4.5 | `Sem/Float.lean`, `Sem/Concrete.lean` | `airlean-test native-suite`, `airlean-test floatcheck` |
| bfloat arithmetic through fp32 with denormal inputs and results flushed | 4.3 | `Sem/Float.lean`, `Sem/FloatProofApple.lean` | `airlean-test native-suite`, `airlean-test floatcheck` |
| SIMD reductions (butterfly) and prefix operations (Sklansky), lowest-lane ties | 4.9 | `Sem/Combine.lean`, `Sem/Group.lean` | `airlean-test native-suite`, `airlean-test grouptest` |
| NaN canonicalisation; arithmetic NaN bits APPROX where visible | 4.5 | `Sem/Float.lean`, `Sem/ApproxRules.lean` | `airlean-test native-suite` |
| fp32 results flushed on the exact value | 4.3 | `Sem/Float.lean` (`Float.tinyFix`), `Sem/Tensor.lean` | `airlean-test native-suite` |
| Happens-before through release / acquire atomics and device-scope fences | 2 | `Sem/RaceDet.lean`, `Check/SyncRace.lean` | `airlean-test native-suite` |
| SIMD-group conflicts SUSPECT, convergent vs divergent message | 1.2 | `Sem/RaceDet.lean`, `Sem/Finder.lean` | `airlean-test native-suite` |
| Uninitialised-read and threadgroup-OOB messages | 3.2, 3.3 | `Sem/Finder.lean`, `Sem/RulesDefs.lean` | `airlean-test native-suite`, `tests/test_lean.py` |
| APPROX values: fast division, `fast_*` and transcendental functions, narrow-operand sqrt / rsqrt / 1/x, half min / max with an inexact constant, relaxed `fcmp` on NaN (`KK_WORKAROUND_14`) | 4.1, 4.6, 12 | `Sem/ApproxRules.lean`, `Sem/Concrete.lean` | `airlean-test native-suite` |
| APPROX values from back-end deviations (folded ties, saturate patterns, udiv / urem near 2^32, popcount, madsat, folded denormals) | 4.4, 4.10-4.12, 4.15 | `Sem/ApproxRules.lean` | `airlean-test native-suite` |
| Exact fast division on index paths; measured math tables; sound ULP intervals for fp32 transcendents | 4.6 | `Sem/FastDiv.lean`, `Sem/MathTab.lean`, `Sem/SpecUlp.lean` | `airlean-test native-suite` |
| Packed FP8 (`E4M3`/`E5M2`), FP4 (`E2M1`), and `UE8M0` MX scales | 4.18 | `Sem/PackedFloat.lean` | `airlean-test native-suite` |
| Grid-axis wrap, launch limits | 6 | `Verdict/Guards.lean`, `Hazard/TraceExtract.lean` | `airlean-test native-suite`, `tests/test_lean.py` |
| Occupancy-dependent spin-wait (`occupancy-hang`) | 1.3 | `Model/Progress.lean`, `Check/Replay.lean` | `airlean-test native-suite` |
| Emulated 64-bit atomics (`atomic64-emulation`) | 5 | `Sem/Finder.lean` | `airlean-test native-suite` |
| `simdgroup_matrix` addresses and arithmetic | 4.17 | `Sem/Combine.lean`, `Sem/Tensor.lean` | `airlean-test native-suite` |
| Tensor operations (`matmul2d`, `convolution2d`, slices, element pointers) | 7 | `Sem/Tensor.lean`, `Sem/TensorProof.lean` | `airlean-test native-suite` |
| Textures and intra-threadgroup texture races | 8 | `Sem/Texture.lean`, `Check/Texture.lean` | `airlean-test native-suite` |

Not modelled:

- Per-SIMD-group barrier arrival counting (1.4), which would let a barrier-divergence finding
  show the race it causes on M4 Pro (macOS 27.2).
- Exact fast division off index paths, `arcp`, and fp32 `fast::rsqrt` outside the measured
  tables: they stay APPROX.
- Commutative CSE of fmin / fmax and fp32 `fmedian3(NaN, NaN, z)` (4.4): back-end dependent.

## 10. Open questions

### Measured differences across Apple M1 (`Apple7`), M2 (`Apple8`), M4 Pro (`Apple9`), M5 Pro (`Apple10`), and M6 (`Apple11`)

Running the hardware measurement probes, live GPU validation canaries, and exhaustive $2^{32}$ fp32 /
$2^{16}$ fp16 math-table checks across five Apple Silicon generations — AWS EC2 `mac2.metal` (Apple
M1) and `mac2-m2.metal` (Apple M2) on both macOS 26.7.3 (`25G342`) and macOS 27.2.1 (`26B131`),
Apple M4 Pro (`Apple9`) on macOS 27.2 (`26B123`), Apple M5 Pro (`Apple10`) on macOS 27.3 (`26C62` & `26C91`),
and Apple M6 (`Apple11`) on macOS 27.2 (`26B123`) — surfaced concrete architectural differences now
modelled directly in Lean and `airlean/profiles/*.json`:

| Behaviour | M1/M2 (`Apple7`/`8`) / macOS 26.7 & 27.2 | M4 Pro (`Apple9`) / macOS 27.2 | M5 Pro (`Apple10`) / macOS 27.3 | M6 (`Apple11`) / macOS 27.2 | AIRLean rule |
|---|---|---|---|---|---|
| FP32 & BF16 subnormals under `air.compile.denorms_disable` | FP32 **FTZ**; software BF16 **no input FTZ** (`bf16_eq_rne = 1.0`, NaN→`0x7fff`/`0xffff`) | FP32 & BF16 **FTZ** (`1.0`, NaN→`0x7fc0`) | FP32 & BF16 **FTZ** (`1.0`, NaN→`0x7fc0`, same as M4 Pro) | **NO FTZ** (`fp32_ftz: false`) — full IEEE-754 gradual underflow on FP32, BF16, `atomic_fetch_add(float)`, `fmin`, `dot`, `fract`, `sign`, `rsqrt`, `sqrt`, `exp2` | `fp32_ftz` per profile (`HwProfiles.lean`, `MathTab.lean`, `Check/Machine.lean`); `ApproxRules.lean` marks `float→bfloat` subnormal/NaN `APPROX` |
| Fast SFU ULP bounds (`fp.math_ulp`) | `fast_{log,log2,log10,sin,cos,tan}` up to 14.48M ULP / `inf` | Tight bounds | Matches M4 Pro | Matches M4 Pro | `SpecUlp.lean` (`specUlp`) returns `none` on `.float` for `fast_{log,log2,log10,sin,cos,tan,sinh,cosh,tanh,asinh,acosh,atanh,sinpi,cospi,tanpi}` (while `fast_exp2`/`fast_exp`/`fast_exp10`/`fast_pow`/`fast_powr` carry finite `6`/`128`/`128`/`64`/`64` ULP bounds with domain cutoffs in `evalRatIv`); all `precise` fns keep sound bounds |
| Dynamic threadgroup memory cliff (`hazards.limits`) | **48 KiB** (`65536 B`: 4/512 mismatches on 26.7 & 27.2) | **64 KiB** (`65536 B`: 0 mismatches) | **64 KiB** (`65536 B`: 0 mismatches; `> 64 KiB` skipped on Apple10+) | **64 KiB** (`65536 B`: 0 mismatches; `> 64 KiB` triggers `AGXk` kernel panic in `agxk_usc_priv_mem_pool_sma.cpp:826`) | Per-profile `tgMemoryWorks` in `HwProfiles.lean`, `Guards.lean`, `Cmd/HazardCheck.lean`, and `Cmd/VerdictCheck.lean` (passed as `tgLimit` to `HazardRules.lean`) |
| Hardware math tables (`MathTab.lean`) | Negative `exp2` differs on **60,991,094** of $2^{32}$ inputs (`exp2(-1.0f) = 0x3efffffe`); `half` (21 fns), `fast_rsqrt`, `fast_sqrt` match 0/$2^{32}$ (`AIRLMT02` `163c4d59...`) | **0 / $2^{32}$** FTZ (`AIRLMT01` `cf56e876...`) | **0 / $2^{32}$** FTZ (`AIRLMT01` `cf56e876...`, identical to M4 Pro) | **0 / $2^{32}$** non-FTZ (`AIRLMT03` `7eceb344...` — identical LUT bytes, subnormal `clz` scaling & truncating `exp2` shift) | `MathTab.lean` supports `AIRLMT01` (FTZ), `AIRLMT02` (FTZ partial, `ops_noExp2_untabled`), and `AIRLMT03` (non-FTZ, `ftz == tableFtz`) |
| Metal 4 `matmul2d` / `cooperative_tensor` (`tensor`) | Unavailable on 26.7; on **27.2**: 8×8 `simdgroup_matrix` (`1.0`), **13/13 `exactTypes` bit-exact** (`tensor_nax: false`) | 8×8 `simdgroup_matrix` tiles (`1.0`); all 13 `exactTypes` bit-exact | **NAX** (`tensor_nax: true`, layout verified): 16×16 tiles (`0.25`) for low-precision `f16`/`bf16`/`i8`/`u8`/FP8/FP4 (27/27 shapes, 13/13 `matmul2d` dtypes, 10/10 `op=0/1` coop inputs, 6/6 FP8/FP4, 10/10 + 9/9 `conv2d`, and 44/44 live `diffexec` bit-exact), 8×8 (`1.0`) when either input is `f32`; 5 half/bf16 matmul value combos not bit-exact (`bit_exact: false`) | **NAX** (`tensor_nax: true`, layout unverified): 16×16 tiles (`0.25`); 5 half/bf16 matmul combos not bit-exact (`bit_exact: false`) | `Tensor.lean` checks `Port.nax` (`exactTypesFor` / `convExactFor`, plus `layoutNax` / `convLayoutNax` across all 13/13 `matmul2d` dtypes, `op=0/1/2`, FP8/FP4 destinations, and 9/9 `convolution2d` dtypes, with fail-closed `APPROX` for unmeasured mixed/packed inputs) and supports Xcode 27.3 `_v3` matmul2d ABI |
| Convergent intra-SIMD-group tg store→load (`ls_tg` / `ls_tg_plain`) | **10,331 / 3,064** (M1), **2,102 / 3,364** (M2) stale reads | 0 stale reads | 0 stale reads | 0 stale reads | Same-SIMD-group races stay `SUSPECT` |
| Uniform float→bf16 anomaly (`anomalies`) | Not reproduced (even on macOS 27.2 — software BF16) | Reproduced | Reproduced | Reproduced | `format-signature` verified on M4 Pro, M5 Pro & M6; capped on M1/M2 |
| Message passing (`plain_data+relaxed_atomic_flag` / `relaxed_atomics`) | 0 / 163,840 weak on 26.7 & 27.2 (SB: 126 M1 / 143 M2) | 51,335 / 163,840 weak (SB: 903; relaxed atomics: 0) | **48** / 163,840 weak (SB: 1,104; relaxed atomics: 0; `corr` intermediate: 4,853) | **116,486** / 163,840 weak (SB: 0; **relaxed atomics: 2**; `corr` intermediate: 4,734) | `race-relaxed-flag` verified on M4 Pro, M5 Pro & M6; capped on M1/M2 |
| 64-bit `ulong` atomic min/max (`atomics.atomics64`) | M1 unsupported; M2 supported | Supported | Supported | Supported | Recorded in probes |
| Metal shader validation format | `Invalid <space> <op> at offset N, executing kernel function` (26.7) / framed (27.2) | `Invalid <op> in '<space>' address space ... executing compute function`, `====`-framed blocks | Same as M4 Pro (`canary.validation_failures() == []`) | Same as M4 Pro (`canary.validation_failures() == []`) | Both formats parsed in `Verdict/StageA.lean` and `Native/Pipeline.lean` |

Remaining open questions:

- Behaviour on M3 (`Apple9`). Run `airlean doctor --probes` and `airlean selftest --share` there to
  contribute a profile ([compat.md](compat.md#adding-a-new-apple-silicon-chip-or-macos-build)).
- Weak message-passing reordering for relaxed atomics alone was observed on Apple M6 (2 weak
  outcomes in `memory.message_passing.relaxed_atomics`), matching GPUHarbor (ISSTA'23) on M1/M2
  under stress through WebGPU; AIRLean still treats relaxed-atomic-only ordering conservatively.
- The algorithms of hardware fp32 `log2`, `sin` and `cos`; no simple model fits them.
- The tensor-op SIMD-group grid of unmeasured shapes, operand types beyond section 7's list, and
  what `convolution2d` writes past its destination in the cases section 7 stops.
- What triggers the uniform float-to-bfloat conversion anomaly (4.8).
- A better design for the read-read coherence probe.
- When the back end folds half `fneg` / `fabs` into a source modifier (which decides whether a
  half NaN keeps its payload), and when it merges commutative fmin / fmax calls.

## 11. Memory access cost (performance channel)

What `airlean perf` counts per AIR line (`perf-access`) and why. These are counts of what a
recording did, never predicted slowdowns, and they never change a finding. Probes:
`eval/research/probes/perf.py` (`perf.device_stride`, `perf.tg_stride`); times are medians of 5 runs
on a shared machine, so only their ratios matter.

**Device memory: 64-byte segments per SIMD access (M4 Pro, Apple9).** MEASURED (M4 Pro / macOS 27.2;
other Apple Silicon generations may differ). One float load per thread, the 32
lanes of a SIMD-group `s` floats apart, over a 64 MiB source that no load touches twice:

| Lane stride (floats) | 1 | 2 | 3 | 4 | 8 | 16 | 17 | 32 | 33 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|
| 64-byte segments per SIMD access | 2 | 4 | 6 | 8 | 16 | 32 | 32 | 32 | 32 | 32 |
| Time per SIMD access vs stride 1 | 1.0 | 1.6 | 2.1 | 2.7 | 5.1 | 9.5-10.0 | 9.9-10.1 | 10.4-10.5 | 10.3-10.7 | 11.4-11.6 |

Time follows the number of distinct 64-byte segments almost linearly and stops growing at 32,
one per lane. This is DRAM-bound streaming; with cache reuse the cost is lower and not modelled.
So the channel reports, per line, the segments of each SIMD access, the minimum its bytes need
(bytes / 64, rounded up, counted from the `MTLBuffer`'s start), and the segments no other access
of the same SIMD-group between the same barriers touches (repeats may be served by the cache).

**Threadgroup memory: every lane on one word mod 32 (M4 Pro, Apple9).** MEASURED (M4 Pro / macOS 27.2;
other Apple Silicon generations may differ). 160 threadgroups of 1024
threads, 4096 threadgroup loads per thread, lanes `s` words apart: strides 32 and 64 (each lane a
different word, all the same word mod 32) were the slowest by a wide margin. A classic 32-bank
model does not fit the rest: odd strides are not uniformly fast and small strides vary between
runs. So the channel reports only that pattern, per line: SIMD accesses whose lanes use more than
one word, all the same word mod 32, and the most such words. Bank conflicts, occupancy, registers
and divergence are left to Xcode (`export --gputrace`).

## 12. Driver and compiler bug ledger (Mesa KosmicKrisp)

Compute-relevant Metal runtime and MSL compiler bugs documented in Mesa's KosmicKrisp workaround
list (Mesa `docs/drivers/kosmickrisp/workarounds.rst`), ported as probes in
`eval/research/probes/driver_bugs.py` (`driver_bugs` in `eval/research/run_probes.py`) and audited with
`--diffexec` on Apple M4 Pro / macOS 27.2 (26B123), Metal toolchain 32023.922:

| Workaround | Bug class | M4 Pro / macOS 27.2 | AIRLean rule / impact |
|---|---|---|---|
| `KK_WORKAROUND_18` | Stale device read after memory barrier / device fence in message passing (reported macOS 26.x, fixed in macOS 27) | Not reproduced (5,120 / 5,120 fresh, 0 stale across 20 runs) | No change; device-scope release/acquire fence ordering holds |
| `KK_WORKAROUND_19` | Threadgroup register spill reading zero under indirect compute dispatch (FB25516856; reported M1/M2 only) | Not reproduced (0 / 512 mismatches vs direct dispatch; also 0 / 512 on M1 & M2 / macOS 26.7.3) | No change |
| `KK_WORKAROUND_15` | `device volatile coherent(device)` load miscompilation (reported macOS 27.0 beta 26A5353q) | Not reproduced (0 / 64 word mismatches; `--diffexec` clean) | No change |
| `KK_WORKAROUND_14` | Folding `NaN * 0.0` or `0.0 < abs(NaN)` under `MTLMathModeRelaxed` (`reassoc nsz arcp contract afn`, without `nnan`) | **Reproduced** (under `MTLMathModeRelaxed`, `0.0f < abs(NaN)` returns `1` while `NaN * 0.0` stays `0x7fc00000`; `fast_math` folds both; `MTLMathModeSafe` returns `0` and keeps `0x7fc00000`) | `AIRLean.Sem.ApproxRules` (`fcmp` with relaxed/fast flags on `NaN` operands) and `AIRLean.Sem.DiffExec.fpInexact` mark relaxed `fcmp` on `NaN` as `APPROX` while `MTLMathModeSafe` stays exact |
| `KK_WORKAROUND_9` | Loop sole-`break` branch reconvergence (`if (simd_is_first()) { ballot = simd_ballot(true); break; }` returns `0xFFFFFFFF` instead of `1 << lane`) | **Reproduced** (all 32 lanes observe `0xFFFFFFFF`) | AIRLean's SIMT post-dominator reconvergence model already agrees with M4 Pro bit-for-bit (one-off `--diffexec` check: 256 / 256 exact bytes, 0 mismatch; not recorded in `results.json`); no rule adjustment required |

---

## Re-detection and false-positive benchmark

> **Note (Lean-native migration):** The Python benchmark/fuzz/target harnesses previously under
> `airlean/dev/`, `airlean/targets/`, `airlean/fuzz/`, `eval/`, and the legacy `scripts/` and
> `tests/{targets,cli,core,sem,symb,fuzz}/` directories were retired when AIRLean migrated to its
> compiled Lean 4 native engine. The tables and methodology below preserve the historical empirical
> benchmark and coverage measurements; active regression, contract, and unit verification runs via
> `cd lean && lake exe airlean-test native-suite` (`37` compiled Lean suites) and the `8` root
> pytest files in [tests/](../tests/README.md) (`tests/test_lean.py`,
> `tests/test_lean.py`, `tests/test_cli_and_host.py`, `tests/test_lean.py`,
> `tests/test_sdk.py`, `tests/test_cli_and_host.py`, `tests/test_lean.py`,
> `tests/conftest.py`).

Three historical measurements recorded prior to the Lean-native migration:

- **Re-detection** (historically `python -m airlean.dev.bench`): how many bugs of [BUGS.md](../BUGS.md) the tool
  detects on its own, by which stage and at which tier, and how many CONFIRMED/DEFINITE findings
  it reports on clean twins (the controls). Every BUGS.md entry was found by AIRLean itself, so
  this is a regression pass rate, not recall on bugs the tool has not seen.
- **Planted defects** (historically `scripts/airsmith_run.py planted`): defects inserted into random kernels.
- **Held-out historical bugs** (historically `python -m airlean.dev.bench_hist`): bugs fixed upstream that
  AIRLean did not choose; this is the recall measurement.

Historical registry and runner lived in `airlean/dev/bench.py` (now retired); committed golden
snapshots and regression fixtures remain in `tests/golden/` and `tests/fixtures/regress/` (checked
by `tests/test_lean.py` and `tests/test_lean.py`). Setting up the historical
library versions: [Reproducing the results](#reproducing-the-results).

- [Baselines and snapshots](#baselines-and-snapshots): [GPU gate and ledger](#gpu-gate-and-real-recording-ledger), [snapshot format](#snapshot-format)
- [Method](#method): [cases](#cases), [fuzzer promotion rules](#fuzzer-promotion-rules), [controls](#controls), [bug classes](#bug-classes)
- [Results](#results): [summary](#summary), [limits and threats to validity](#limits-and-threats-to-validity)
- [Planted defects (random kernels)](#planted-defects-random-kernels)
- [Held-out historical bugs](#held-out-historical-bugs)
- [What the tool does not catch, and why](#what-the-tool-does-not-catch-and-why)
- [Validation](#validation): [proof hygiene](#proof-hygiene), [Lean re-check](#lean-re-check-of-the-known-findings), [active verification suites](#active-verification-suites--historical-snapshots)
- [Reproducing the results](#reproducing-the-results) and [Kernel coverage](#kernel-coverage)

```bash
python -m airlean.dev.bench --list                       # the case registry
python -m airlean.dev.bench --out results.jsonl          # every case, one at a time
python -m airlean.dev.bench --cases K1,N11,C-* --out r.jsonl
python -m airlean.dev.bench --summary results.jsonl      # the summary of a results file
python -m airlean.dev.bench --summary results.jsonl --markdown   # plus the per-case tables
```

Options: `--cases` (case ids, bug ids or globs), `--max-mem-gb` (default 8; a case that needs
more is `skipped-memory`), `--timeout` (per case, default 1800 s), `--out` (JSONL, appended; the
last line per case wins), `--workers` (cases in parallel, default 1; at most two analysis
processes in total), `--max-load` (wait before a case while the 1-minute load average is above
it; sets `AIRLEAN_MAX_LOAD`; default: `$AIRLEAN_MAX_LOAD`; unset or 0 = no waiting). Every case runs in its own child process, so a
crash or timeout stays with the case; fuzz cases run in the library's own venv
(`out/venvs/...`). Running cases needs a source checkout (`airlean.dev*` is excluded from wheels;
`--list` and `--summary` bypass the checkout guard in non-checkout source imports).

Every result line carries an environment manifest: AIRLean commit (`+dirty` with uncommitted
changes to tracked files only, via `--untracked-files=no`), Python, macOS build, GPU, the library versions of every venv, and the llama.cpp
commit. `--summary` refuses to merge lines whose manifests differ and names the fields.

Exit code: 1 when a control has a CONFIRMED/DEFINITE finding (a false positive), 2 when
`--summary` refuses mixed manifests or `--cases` matches nothing, 4 outside a source checkout or
on any `ToolError`, else 0 (also when bug cases are missed).

### Baselines and snapshots

#### GPU gate and real-recording ledger

Two committed baselines catch verdict changes between benchmark runs. Both run stage B without
the time-adaptive extra threadgroups and with one analysis process, so their verdicts do not
depend on machine speed. Outcomes of launches that reached a time limit are stored but not
compared.

- `scripts/gpu_gate.sh [CASE ...] [--update] [--include-optional]`: every control and every bug
  case whose path runs the analysis stages (`san`, `fixture`, `target`, `diffexec`,
  `sentinel_variant`), through the bench's own runners (including optional `bugdb/<ID>/gate/` or
  `$AIRLEAN_PRIVATE_BUGS` cases; optional-venv cases run when `--include-optional` is passed).
  One snapshot per case in `tests/golden/gpu/` (format below): the bench status, then per launch
  the findings, `inputs_exact` and the not-analysed reason. Not compared: the races stage A's GPU
  repeats observe, and, in the two cases whose recorded program is itself nondeterministic
  (`RACY` in `scripts/gpu_gate.py`), everything but the bench status and whether a
  CONFIRMED/DEFINITE finding was found. It prints every difference from the committed files;
  exit 1 on a difference, 4 when a case could not run. It runs `.venv/bin/python` (`PYTHON=`
  overrides); in a git worktree, the main checkout's, importing the worktree's `airlean`.
- `python scripts/ledger.py [NAME ...] [--update] [--models DIR] [--max-load N]`: four small
  inference runs (tiny Llama-style
  models in MLX and PyTorch MPS, a small CNN in PyTorch, llama.cpp on stories15M q4_0), each
  recorded into a temporary directory and analysed as `airlean check` does. Only the summary is
  kept, in `tests/golden/ledger.json`: CONFIRMED/DEFINITE findings and counts per kind, the
  analysed and exact-input shares of the launches, and time-limited launches (with `scripts/ledger.py`
  also tracking throughput, `lean_cannot_check`, `lean_no_checker` and `disagreements` on fresh
  updates). It prints the diff
  from the committed ledger; exit 1 on a difference (taking precedence over 4 when running without `--update`), 4 when a run failed.

#### Snapshot format

Format 1, frozen ([compat.md](compat.md#stability)); `airlean selftest` reads it. One JSON
object per case, `tests/golden/<case>.json` or `tests/golden/gpu/<case>.json`:

- `case`: the case name;
- `launches`: a list of entries, each with `launch`, a name unique in the snapshot, and any of:
  `kernel`; `status` (the bench status in the first entry, `case`; else the outcome of a
  stage-D launch or a harness case); `inputs_exact` (bool); `not_analysed` (the reason, or
  null); `time_limited` (bool); `findings` (a list of `{kind, tier, kernel, line}`, plus
  `where` for hazard findings); `nondeterministic` (findings of stage A's repeats);
  `definite_found` (bool, RACY cases); `tier`, `kind` and `known` (fuzz records and probes).

The comparison matches entries by `launch` and compares
every key either side has, except `time_limited` and `nondeterministic`, and except the
outcome keys of a launch that reached its time limit. A new key is a compatible change.
Version 1 has no `format` key; a
change of what a key means would write `"format": 2`. `tests/test_lean.py` checks the
frozen contract schemas and `tests/test_lean.py` checks regression fixtures against
committed snapshots.

### Method

#### Cases

Every row of BUGS.md section A has at least one case (8 of 8), and 34 of the 41 rows in section B
have cases (42 of 49 BUGS.md rows total; the remaining 7 without cases are `B-mlx5060`,
`B-mlxlm2010`, `B-mlxlm2172`, `B-torch200736`, `B-torch200789`, `B-ggml32621`, and
`B-tinygrad-assign`). A case names one detection path of the tool:

| path | what runs | what counts as a detection |
|---|---|---|
| `fuzz` | the API fuzzer's `evaluate` + `Triage` (3/3 reproduction, CPU cross-check, minimisation, fresh-process repro, known-bug labelling) on fixed case seeds and/or a short deterministic campaign of the op family; with `oracle: metamorphic` in the case params, the metamorphic oracle instead | a CONFIRMED record attributed to the bug |
| `san` | a short program recorded with the dispatch recorder, then the pipeline of `airlean analyze` (stage A GPU validation and nondeterminism, stage B, the AIR lint, the inter-dispatch checks) | a CONFIRMED/DEFINITE finding of the expected kind (and kernel) |
| `fixture` | stage B on the committed regression fixtures (`tests/fixtures/regress`) | DEFINITE of the expected kind |
| `target` | `airlean/targets/{inductor,tinygrad,mlx_jit,candle}.py` cases: functional check (triaged via `airlean/targets/triage.py` for `inductor`, `tinygrad`, and `mlx_jit`), or recorder + pipeline (`sanitize` mode, as used by `candle`), or stage D on the generated kernels | sanitize/diffexec/triaged harness: CONFIRMED/DEFINITE of the expected kind; untiered non-exact float functional mismatch: see "Statuses" |
| `ggml_audit` | one shared run of `python -m airlean.targets.ggml audit` over the ops of all ggml cases | a finding re-run alone with the same outcome, labelled with the audit's signature |
| `boundary` | `airlean dev fuzz --oracle boundary` row-replication checks (`boundary-rows`) | a CONFIRMED `boundary-rows` finding attributed to the bug |
| `sentinel_variant` | Lean `sentinel-leads` -> beyond-sentinel fuzz query -> `CONFIRMED` verification | a CONFIRMED finding attributed to the bug |
| `large` | a test of `airlean/fuzz/large.py` (GPU up to 3x, CPU backend once) | fails 3/3 on the GPU, CPU passes |
| `large_stride` | historical large-stride probes: a strided view of a 2-4.4 GiB buffer whose stride puts one offset just past 2^31 / 2^32, run in fresh processes | a probe CONFIRMED (wrong past the limit, control stride exact, CPU or contiguous copy exact, fresh-process repeat) and labelled with the bug |
| `diffexec` | stage D on a Metal probe | CONFIRMED `gpu-interp-mismatch` |
| `none` | no detection path in the tool | the reason is recorded |

**Attribution.** A finding counts for a bug only if it is attributed to it: by the tool's own
label (fuzzer `KnownBug`, ggml audit signature) or by a stated fallback predicate on the
regenerated case (`ATTRS` in `bench.py`). Every fuzz and audit case names a signature; the
predicates only report a hit that the signature missed (`labelled known: no`). A CONFIRMED
finding of another bug of the same op is "unattributed" and does not count.

**Statuses.** `detected` = CONFIRMED/DEFINITE and attributed. `suspect` = only SUSPECT findings
(for example races that do not reproduce in a fresh process, or GPU exceptions that are not
library-internal; see "Fuzzer promotion rules"). `candidate` = an untiered target-harness
functional mismatch (for example a non-exact float mismatch not confirmed by stage D or
`fuzzcheck`; exact finite mismatches and deterministic internal errors are triaged to
CONFIRMED by `airlean/targets/triage.py`). `missed`, `skipped-memory`, `skipped-path-none`,
`skipped-unavailable`, `error`.
Only `detected` counts towards the re-detection rate.

On a control: `fp` = at least one CONFIRMED/DEFINITE finding (counted even when not everything
was analysed). `clean` = no such finding and everything the case ran was analysed: every launch
signature by stage B, every fuzz case evaluated, every large-stride probe tiered, every harness
case compared, every stage-D launch compared. Otherwise `not-analysed`, which is not clean. An
untiered functional mismatch of a target harness on a control is `candidate`.

**Input origin.** `auto`: the input was produced by the tool (a fuzz case seed of an earlier
unaided campaign, a deterministic campaign, a target harness case list, the audit's case
generator). `targeted`: a short program written for the bug's code path (the `san` snippets, the
regress workloads that follow the upstream issue, the fixtures). "Unaided" counts only `auto`
detections.

**Fuzz seeds.** The fixed seeds are the case seeds recorded by the original unaided campaigns;
case generation is deterministic, so a seed regenerates the same case. Replaying a seed measures
whether today's triage still confirms and labels the bug, not how long a campaign needs to hit
it. Where a historical seed now generates a different case, the registry names other generator
seeds, and a test checks that they still give the intended case.
Cases with `search` also run a campaign of N cases drawn the way `airlean dev fuzz` draws them, from
a fixed campaign seed.

#### Fuzzer promotion rules

Two triage routes (`airlean/fuzz/triage.py`, tests in `tests/fuzz/test_fuzz_tiers.py`) can give
CONFIRMED where otherwise only SUSPECT is possible.

**GPU exceptions.** A GPU exception is CONFIRMED only when all of these hold:

- the exception text is library-internal;
- it is raised 3/3 with the same type and class;
- the CPU backend runs the same inputs without raising;
- the standalone repro raises it again in a fresh process while the CPU does not.

Rules for the exception text (`classify_gpu_error`):

- **Rejection, never promoted.**
  - Exception types: `NotImplementedError`, `ValueError`, `TypeError`, `MemoryError`,
    `IndexError`, `KeyError`.
  - Text containing: "not supported on mps", "not implemented for", "not implemented",
    "notimplemented", "not supported", "unsupported", "not yet supported", "nyi:", "nyi ",
    "out of memory", "outofmemory", "insufficient memory", "bad_alloc", "failed to allocate",
    "memory allocation", "cannot allocate".
- **Internal.**
  - Text containing: "unable to load kernel", "unable to load function", "failed to create
    pipeline", "failed to create function state object", "mtlcompiler", "program_source",
    "internal assert failed", "failed assertion" (MPS / MPSGraph assertion aborts).
  - A worker that dies from SIGSEGV, SIGBUS or SIGABRT.
  - The error text of a `KnownBug` that sets `internal_error`.
- **Anything else** (other Python-level errors, SIGKILL, hangs): stays SUSPECT.

The rejection rules are checked first and win. An exception that the CPU also raises is dropped.
A worker that dies is CONFIRMED (`driver.crash_triage`) only if all three fresh GPU replays die
from the same internal signal, no replay prints rejection text, and the CPU replay exits 0 with
no error in its JSON.

**float64 arbiter for special values.** The rule "the CPU backend must not show a candidate" can
hide a GPU bug when the CPU is wrong on other elements. For ops whose reference is an independent
float64 NumPy evaluation (`OpSpec.ref_float64`: the element-wise unary/binary families, `lerp`,
`nextafter`), when the GPU or the CPU shows a special-value candidate, triage:

1. judges up to 512 elements where the GPU and CPU outputs differ, one by one, against the
   float64 reference;
2. drops every element where the CPU is wrong;
3. keeps the elements where only the GPU gives a wrong special value;
4. triages a sub-case of 8 of the kept elements with the full pipeline: 3/3, CPU clean on the
   sub-case, minimisation, fresh process.

If the CPU is wrong wherever the GPU is, the record stays SUSPECT.

#### Controls

Control cases (`C-*`) run the same paths where the bug is absent: the regress negative controls
(`airlean/dev/workloads_*.py`), the fixed kernels or fixed launch of the regression fixtures,
fuzz seeds of fixed bugs on library versions where they are fixed (a pinned torch nightly, a
pinned MLX main commit, MLX main with an upstream fix patch applied), Inductor sanitizer runs on
the nightly, two short fuzz campaigns (torch nightly reduce family, MLX main reduce/softmax), the
boundary rows case on a fixed MLX, and large-stride probes whose index math is 64-bit.
Every CONFIRMED/DEFINITE finding on a control is a false positive. `--list` shows the exact
versions.

#### Bug classes

memory safety (out-of-bounds, 32-bit offset overflow, uninitialised / inactive-lane reads,
launch truncation), race (including lost atomic updates), numeric/semantic (wrong values from
a wrong algorithm, stride or dispatch decision), missing kernel/abort (exceptions, aborts,
segfaults), compiler (Apple GPU back end).

### Results

The result lines of the last full run (2026-12-16, commit `797523e03dfc`, with Lean deciding
every CONFIRMED and DEFINITE tier; not yet re-run since the post-`797523e03dfc` registry additions
noted below), each with its environment manifest, are committed as
`eval/bench/results.jsonl` (historical archive prior to the Lean-native migration): one run of every case on an Apple M4 Pro (20 GPU
cores, 48 GB), macOS 27.2 (26B123), Python 3.12.7, MLX 0.32.4 / 0.32.5 / main b38ebf4, PyTorch
2.9.1 / 2.15.0 / 2.17.0.dev20261209, llama.cpp `b13115` (`98c7da3730c4`). The summary below and the per-case tables
are the output of

```bash
AIRLEAN_PRIVATE_BUGS= python -m airlean.dev.bench --summary eval/bench/results.jsonl --markdown
```

(`AIRLEAN_PRIVATE_BUGS=` ensures a checkout with a private bug root does not merge private results
into the public summary.)

A bug with several cases counts once, with its best status.

#### Summary

**Re-detection, not recall.** All 42 bugs of this run were found by AIRLean itself: 8 in
BUGS.md section A (unreported or still open upstream when AIRLean found them) and 34 in section B
(already reported upstream before AIRLean found them unaided). 30 of 42 are re-detected (0.71,
Wilson 95% interval 0.56-0.83); section A 7 of 8 (0.88, 0.53-0.98), section B 23 of 34 (0.68,
0.51-0.81). 20 of the 30 come from input the tool generated itself; for 10 only a short program
written for the bug's code path reaches it. This says the tool still finds what it found before;
it says nothing about bugs of a kind it has never found.

| class | bugs (A + B) | re-detected | rate | Wilson 95% | from tool-generated input |
|---|---|---|---|---|---|
| memory safety | 19 (2 + 17) | 15 | 0.79 | 0.57-0.91 | 7 |
| race | 5 (1 + 4) | 4 | 0.80 | 0.38-0.96 | 2 |
| numeric/semantic | 16 (5 + 11) | 11 | 0.69 | 0.44-0.86 | 11 |
| missing kernel/abort | 2 (0 + 2) | 0 | 0.00 | 0.00-0.66 | 0 |
| **all** | **42 (8 + 34)** | **30** | **0.71** | **0.56-0.83** | **20** |

The intervals are wide because the classes are small: a class of 5 bugs cannot tell 0.5 from
0.9.

**Controls: 30 cases, 0 CONFIRMED/DEFINITE findings.** 28 are `clean` (everything they ran was
analysed). With 0 false positives in 28 judged controls, the rule of three bounds the
false-positive rate per control at 3/28 = 0.107 (95%). This is a bound per control case, not per
launch or per real program; the controls are fixed twins of detected bugs, not a sample of
ordinary code. Two controls are `not-analysed`: `C-regress-torch-cumsum` and
`C-regress-torch-index_add_aligned` record only torch 2.9.1 MPS kernels (Apple code, interpreted
only with `--apple-air`), so `airlean check` exits 3 on them (`tests/sem/test_check_recall.py`). They
show that such a run is not reported clean; they are not evidence of zero false positives and are
left out of the bound. The held-out benchmark below gives a second false-positive measurement,
on real upstream code.

**The race checker has no true positive from an independent source.** The 5 benchmarked race bugs
were all found by AIRLean: 1 self-found (section A, N11), 4 already reported upstream (section B:
mlx#4807, torch#207900, torch#208128, torch#203356), so upstream confirms they are real, but they
entered the list because AIRLean found them. Stage B's `race` finding re-detects mlx#4807,
torch#207900 and torch#208128 (DEFINITE; stage A also CONFIRMED mlx#4807 and torch#208128). N11
is re-detected by the fuzzer and the AIR lint. torch#203356 stays SUSPECT. The held-out benchmark
has 2 race cases (1 detected).

**Stage A versus stage B.** Of the 14 bugs re-detected through the sanitizer paths (`san`,
`fixture`, `target`), 6 have no stage-A finding in any of their cases: N11 (lint), K1,
B-mlx4772, B-mlx4717, B-torch207900, B-torch207536. Metal's shader and API validation on the
replayed launches does not see these; stage B, the lint or the launch checks do. Stage A's replay
is not the same as running the program itself under `MTL_SHADER_VALIDATION=1`.

Of the 12 bugs not re-detected in the 2026-12-16 snapshot:

- 8 had no detection path (`path: none`) in that snapshot (`N80`, `B-torch187089`,
  `B-torch175190`, `B-torch201745`, `B-tinygrad18701`, and the three candle bugs); since then
  `B-torch201745` gained `sentinel_variant`, and `B-tinygrad18701` plus the three candle bugs
  gained `target`, leaving **3** registered as `path: none` in `airlean/dev/bench.py` (`N80`,
  `B-torch187089`, `B-torch175190`; `N80` is detected via `fuzz (CONFIRMED)` per `BUGS.md`, but
  remains `path: none` in `bench.py` because no fixed fuzz seeds are recorded yet).
- 2 were untiered functional candidates in that snapshot (`B-inductor-argtie`, `B-inductor-misc`);
  since then `airlean/targets/triage.py` routes them through `verdictcheck` (`observed` `harness`
  and `gpu-error`) to `CONFIRMED` in the GPU gate. (`eval/bench/results.jsonl` predates these
  registry additions and has not been re-run since.)
- 2 only reach SUSPECT: B-torch202600, B-torch203356. (B-mlx5079 is SUSPECT through the
  fuzzer but re-detected by its `san` case.)

No case errored and none was `missed`.

#### Limits and threats to validity

- **Self-selection.** Every bug was found by AIRLean, and 16 of the 18 fuzz re-detections only
  replay the case seeds of the campaign that first found the bug (the other 2 also run a short
  campaign). `missed` is therefore close to 0 by construction. An unbiased rate needs bugs chosen
  without the tool: see "Held-out historical bugs" (17 of 55, 0.31).
- **Small classes.** 5 races, 2 aborts, no compiler bug: Wilson intervals 0.58 to 0.66 wide.
- **One run, one machine.** Each case ran once, on one M4 Pro. Nondeterministic bugs
  (torch#203356, torch#202600, mlx#5079 through the fuzzer) can flip between runs. Bit-exactness
  and lock-step results are M4-specific; other chips are untested ([compat.md](compat.md)).
- **Controls.** 28 judged controls bound the per-control false-positive rate only at 10.7%, and
  they are fixed twins of detected bugs; 2 more analysed nothing.
- **Targeted inputs.** 10 of the 30 re-detections need a short hand-written program aimed at the
  bug; in a real program the same launch is one of thousands and may be sampled or capped.
- **Coverage gaps.** 8 bugs had no detection path in that run (3 today); they are counted in the
  denominator, not dropped.
- **Version drift.** The torch nightly and MLX main controls are pinned builds; a later nightly
  or main commit is a different control.

### Planted defects (random kernels)

Detection and false positives per stage on defects the tool has not seen. `airsmith.plant`
(`tests/airsmith.py`) inserts one defect into a random UB-free kernel, just before its output
stores, and keeps the same kernel with the defect fixed as its twin. Each cell: mutants whose
defect the stage reports as CONFIRMED / DEFINITE of the planted kind (at a planted source line
for B and C; A and D give no line) / mutants with any other CONFIRMED / DEFINITE finding / twins
with any CONFIRMED / DEFINITE finding.

```bash
python scripts/airsmith_run.py planted --seeds 64      # odd seeds use generate(ext=True)
```

One run on synthetic single-defect kernels, seeds 0 to 63, M4 Pro, macOS 27.2 (no results file,
commit SHA, or date is committed for this run; the command above re-runs it, about 4 minutes per
16 seeds):

| defect (bug / twin) | mutants | stage A | stage B | stage C | stage D |
|---|---|---|---|---|---|
| oob-read: `iu[gid + 1u]` / clamped index | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| oob-write: every `ou` store one element on / as generated | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| race: threadgroup exchange between simdgroups without its barrier / with it | 47 | 6 / 0 / 0 | 47 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| uninit-read: threadgroup slot 0 never written / written | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| barrier-divergence: barrier under `lid < tg/2` / unconditional | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| int-overflow: `int * 3` (nsw) into an index / in uint | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| div-by-zero: `/ (lid & 7u)` / `/ ((lid & 7u) \| 1u)` | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |

- No stage reported anything on the 431 twins, and no stage reported a finding of another kind
  or at another line on the 431 mutants.
- Stage A sees what the GPU shows: the validation layer catches every out-of-bounds access, and
  repeats caught 6 of the 47 races as nondeterministic output. Stage C decides out-of-bounds
  accesses, overflow and division by zero only, by design. Stage D compares values: a defect
  whose GPU value the interpreter does not claim (unknown bytes, UB) is never a mismatch, so 0
  is the expected count.
- Races are planted only with 64 or more threads per threadgroup: inside one simdgroup the same
  exchange is SUSPECT by design ([apple-gpu.md](apple-gpu.md) 1.2). A narrowed index is not
  planted: it stays in bounds and is no UB, so only a value oracle could see it.
- Limits: one defect shape per kind at one position, on generated code; the mutants test the
  detectors, not the reach of sampling and caps on real workloads.
  `tests/symb/test_airsmith.py` runs every kind through stage B on two programs in the fast suite.

### Held-out historical bugs

Recall on bugs AIRLean did **not** choose: GPU-correctness bugs fixed upstream in llama.cpp's
Metal backend, MLX and PyTorch MPS, run where the bug is present (the parent commit or wheel)
and where it is fixed (Defects4J style).

```bash
python -m airlean.dev.bench_hist --list                         # the frozen cases
python -m airlean.dev.bench_hist --oracle-only --cases 'H-ggml*' # the triggers alone, no AIRLean
python -m airlean.dev.bench_hist --out r.jsonl                  # oracle + airlean check, both sides
python -m airlean.dev.bench_hist --summary r.jsonl              # recall and false-positive summary
python -m airlean.dev.bench_hist --summary r.jsonl --markdown   # per-case Markdown table (replaces summary)
python -m airlean.dev.bench_hist --clean                        # delete the builds and venvs
```

#### Method

- **Cases.** `eval/bench/hist-cases.tsv`, frozen before any `airlean check`
  run: fix PRs sampled by a GitHub search before AIRLean ran on any of them (every llama.cpp/ggml
  and MLX row of the sample, and 27 PyTorch rows). Each row names the commit or wheel with the
  bug (`parent`), the one with the fix (`fix`), a bug class, a CWE, the trigger and the kernels
  the fix touches. Rows are not edited after their first AIRLean run.
- **Exclusions**, decided from the PR text alone: bugs in BUGS.md (found by AIRLean, so not
  held out), host C++ thread or lifetime bugs, bugs on other GPU families (M5 NAX, the Metal
  tensor path, M1/M2 limits), and changes that are not wrong GPU results or accesses.
  **not-run**: no trigger small enough, no wheel on one side, or more memory than the run allows.
- **Triggers** come from the PR: its own regression test (`tbo:fix`, test-backend-ops built from
  the fix's test file against the parent's ggml), the upstream test it cites (`tbo:self`), or its
  report (a spec of the ggml audit harness, `test-llama-archs`, or a Python program under
  `eval/bench/hist/` that exits 1 when the result is wrong). Each was first run on its
  own (the *oracle*): it fails at the parent and passes at the fix, except where the bug is
  silent without Metal validation (stated per case).
- **Builds.** llama.cpp: one blobless clone, each side built with CMake/Ninja, the binary's
  library closure cached under `out/build/hist/bin/<commit>` (LRU, 10 GB). MLX/PyTorch: one `uv`
  venv at a time under `out/venvs/hist/`. `--clean` deletes both.
- **Judgement.** `airlean check` with default settings on the trigger at both sides. *detected*:
  a CONFIRMED or DEFINITE finding at the parent on one of the case's kernels whose (kind, kernel)
  does not appear at the fix. *missed*: the run was analysed and no such finding. A failing
  trigger makes check exit 3 (the program exited with a non-zero status or signal); when that is
  the only reason and launches were recorded, check analysed every recorded launch and the run counts.
  *not-analysed*: check could not finish (time limit, a cut recording, a tool error, only Apple
  kernels, no launch). Recall = detected / (detected + missed + not-analysed), with a Wilson 95%
  interval.
- **False positives.** Every CONFIRMED/DEFINITE finding at the fix side was checked by hand
  (`eval/bench/hist-notes.tsv`, column `fix`): `true` when it is real and not
  the case's bug, else it is a false positive. The fix sides on which check finished are the
  controls of the false-positive rate.
- **Time to detect** is the wall time of `airlean check` at the parent (recording, both stages,
  hazard checks), on a shared machine.

#### Results

All 55 run cases on M4 Pro, macOS 27.2, Python 3.12.7 (collected across four commits on
2026-12-13: `ad1015fb3932`, `a1a72505aff2`, `2cbdb483bf5e`, and `477944bbda10+dirty`; the
`+dirty` subset had uncommitted working-tree changes during collection and is not strictly
reproducible from a clean git commit). The result
lines, each with its manifest, are `eval/bench/hist-results.jsonl`;
`--summary` prints the summary below and `--summary --markdown` prints the per-case table (with
the reason for every miss, exclusion and not-run row):

```bash
python -m airlean.dev.bench_hist --summary eval/bench/hist-results.jsonl
python -m airlean.dev.bench_hist --summary eval/bench/hist-results.jsonl --markdown
```

This held-out run predates Lean deciding every tier; the
[Lean re-check below](#lean-re-check-of-the-known-findings) covers the golden, GPU gate, and
re-detection fuzz findings, not `hist-results.jsonl`.

**Recall on held-out bugs: 17 of 55 (0.31, Wilson 95% 0.20-0.44)**; 29 missed, 9 not analysed.
Compare the 0.71 of the re-detection benchmark: most upstream bugs are wrong values, which
AIRLean does not claim to find unless they also make an invalid access or a race.

| bugs | detected | run | Wilson 95% |
|---|---|---|---|
| invalid access or race (OOB 5/8, INTOVF 2/2, DTYPE 1/1, MISALIGN 1/1, RACE 1/2) | 10 | 14 | 0.45-0.88 |
| other classes (LAYOUT 4/14, LOGIC 3/9, MISSING 0/5, NAN 0/3, HOSTSYNC 0/2, LAUNCH 0/2, APIMISUSE, CACHEKEY, COMPILER, INACTIVE, NONDET, PREC 0/1 each) | 7 | 41 | 0.09-0.31 |
| **all** | **17** | **55** | **0.20-0.44** |

The 7 detections in the other classes are bugs whose wrong index, stride or shape also makes an
invalid access or a race (negative strides, a grouped convolution routed to the ungrouped
kernel, a mask read past its end, two threads writing one element).

**False positives: 1 of 52 controls (0.02, Wilson 95% 0.00-0.10).** Of the 55 fix sides, 52 were
analysed: 43 without a CONFIRMED/DEFINITE finding, 8 with real findings that are not the case's
bug (each checked by hand; the MLX ones and two of the three PyTorch ones confirmed by Metal
shader validation, while `H-torch184328` is a data race), and 1 false positive:

- **H-mlx4650.** MLX 0.32.4, `mx.zeros(4).at[idx[::-1]].add(upd)`: stage B reported a DEFINITE
  out-of-bounds write in the JIT scatter kernel. The index is a reversed view: its binding starts
  12 bytes into the buffer and the kernel reads the bytes before that, which the recording did
  not keep, so stage B made them up. On the GPU the write is in bounds and Metal validation sees
  nothing. Fixed since: the bytes before a binding offset are taken from the recording, and
  generated bytes there are not exact, so an index read from them cannot give DEFINITE
  (`tests/sem/test_sem_extent.py`).

**Time to detect** (check at the parent, detected cases): median 13 s, max 1,400 s.

**Why the misses were missed:** 19 of 29 are value bugs (wrong index, stride, NaN, precision,
tie order) with no invalid access or race (two of those, `H-mlx3804` and `H-torch181151`, also
have unrelated pre-existing `oob-read` findings at both sides); 3 are host-side errors with no
wrong GPU access (a JIT failure, a missing kernel, backward logic); 2 are host-side synchronisation
bugs that leave only SUSPECT dispatch races; one is a miscompilation that only `--diffexec` finds;
one exceeds the 32 KiB threadgroup memory limit, reported only as SUSPECT `launch-limit`; one is
an API misuse seen only by Metal's API validation layer; one (`H-torch184328`) has a separate real
finding of the same kind and kernel at both sides, so the rule cannot tell them apart from the
bug; one trigger never fails. Of the 9 not analysed, 5 fail on the host before or while launching, 2 run only
Apple MPS kernels, one did not finish in time and one hit a tool error.

Not covered yet: 34 not-run rows (reasons in the per-case table), the PyTorch rows not examined,
candle and tinygrad, repeat runs of the nondeterministic cases, and a second machine.

### What the tool does not catch, and why

From the re-detection run above:

- **Intended rejections stay SUSPECT.** B-torch187089 is not reached (the fuzzer's
  `grad_ctc_loss` is float32 only). If it were, its error ("not implemented for 'Half'") is on
  the rejection list and would stay SUSPECT: a missing dtype dispatch looks like a documented
  limitation, and the exception classifier cannot tell the two apart.
- **Nondeterministic wrong values stay SUSPECT.** B-torch202600, B-torch203356 and B-mlx5079
  (through the fuzzer) stay SUSPECT. These are races or uninitialised reads, so the 3/3 and
  fresh-process rules reject them. Replaying the minimised repro under the dispatch recorder and
  the analysis stages can confirm the underlying memory bug or race: `B-mlx5079/san` does this
  for B-mlx5079 (CONFIRMED at stages A and B).
- **Target-harness functional candidates (`B-inductor-argtie`, `B-inductor-misc`):**
  `airlean/targets/triage.py` routes `inductor` and `mlx_jit` functional `mismatch` and `error`
  candidates through the 3/3 GPU, CPU, and fresh-process gate decided by `verdictcheck`
  (`observed` `harness` for exact finite mismatches, `gpu-error` for library-internal errors).
  Non-exact float mismatches stay `SUSPECT` unless stage D or `fuzzcheck` confirms them;
  B-inductor-argtie (exact index mismatch) and B-inductor-misc (deterministic Metal compile
  error with CPU passing) both reach `CONFIRMED` in the GPU gate.
- **No benchmark detection path (3 bugs in `airlean/dev/bench.py` on `main`; 8 in the 2026-12-16
  snapshot):** `N80` (detected via `fuzz (CONFIRMED)` per `BUGS.md`, but still `path: none` in
  `bench.py` without recorded fixed seeds), `B-torch187089`, and `B-torch175190` (`B-torch201745`
  uses `sentinel_variant`; `B-tinygrad18701` and the three candle bugs use `target`). They were
  found by hand-written sweeps, unseeded fuzz runs, or unsupported rejection paths.

### Validation

#### Proof hygiene

Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable built from the proofs
([lean.md](lean.md)). CI and the fast suite run these checks:

```bash
python3 scripts/lean_forbidden.py lean                                                     # prints "clean: N Lean files", exit 0
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean  # only propext, Classical.choice, Quot.sound
cd lean && lake build airlean-test && lake exe airlean-test native-suite                   # 37/37 compiled native Lean suites
```

#### Lean re-check of the known findings

Historical full re-detection run (2026-12-16, public `main` `797523e03dfc`, Apple M4 Pro / macOS 27.2
build `26B123`, archived prior to the Lean-native migration), with Lean deciding every CONFIRMED and DEFINITE tier
(note: no standalone JSONL tally artifact or script is committed for this 70-finding summary, and
the `benchmark cases (fuzz): 6` row reflects a 6-case fuzz subset checked during that re-check
rather than all 18 detected fuzz cases):

| source | findings | confirmed | SUSPECT by design | refuted | lost |
|---|---|---|---|---|---|
| golden cases (regression fixtures, `tests/kernels` cases) | 28 | 27 | 1 | 0 | 0 |
| GPU gate | 36 | 35 | 1 | 0 | 0 |
| benchmark cases (fuzz) | 6 | 6 | 0 | 0 | 0 |
| **total** | **70** | **68** | **2** | **0** | **0** |

The two SUSPECT findings are one bug (`B-mlx4430`'s `oob-write`, kept SUSPECT on purpose as a
fault after an OOB store); its launch keeps its other DEFINITE findings, and all 30 gate controls
stay clean.

#### Active verification suites & historical snapshots

| suite / snapshot | what | command |
|---|---|---|
| compiled Lean native suites | `37` compiled Lean 4 suites (`lean/CmdTest/NativeSuite*.lean`) | `cd lean && lake exe airlean-test native-suite` |
| fast E2E & contract pytest suite | `8` root test files (`tests/test_lean.py`, `test_contracts.py`, `test_native_cli_e2e.py`, `test_regression_bugs.py`, `test_recorder_and_api.py`, `test_metal_host.py`, `test_docs_and_hygiene.py`, `conftest.py`) | `.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"` |
| golden (`tests/golden/`) | 13 GPU-free snapshots + 3 report texts (`tests/golden/report/`) | `.venv/bin/python -m pytest tests/test_lean.py tests/test_lean.py` |
| historical GPU gate (`tests/golden/gpu/`) | 55 cases (25 bugs, 30 controls) | *(retired `scripts/gpu_gate.sh`; snapshots kept for reference)* |
| historical ledger (`tests/golden/ledger.json`) | 4 inference runs (MLX, PyTorch MPS, llama.cpp) | *(retired `scripts/ledger.py`; snapshot kept for reference)* |
| historical real-workload FP sweep | 14 workloads (12,927 launches; 0 FPs; 1 real `mlx#4772` on MLX 0.32.4; single-machine M4 Pro / macOS 27.2 run) | *(retired `scripts/fp_sweep/run.py`)* |

False-positive policy: any reported CONFIRMED/DEFINITE FP takes priority, is demoted to SUSPECT
within the release, fixed in the Lean evaluator/rules (never by filtering kernel names), and locked
in [BUGS.md](../BUGS.md) section C and the native Lean / regression suites
(`lean/CmdTest/NativeSuite*.lean`, `tests/test_lean.py`).

### Reproducing the results

Active validation from the repository root (reference machine: Apple M4 Pro 48 GB, macOS 27.2):

- **Level 1 (GPU-free, under a minute):**
  ```bash
  .venv/bin/python -m pytest -q -m "not gpu and not corpus and not slow"
  cd lean && lake exe airlean-test native-suite
  ```
- **Level 2 (one bug at a time, no AIRLean install required):** run any `<folder>/repro.py`
  (or `run.sh` for ggml C repros) from [`qwopqwop200/AIRLean-bugs`](https://github.com/qwopqwop200/AIRLean-bugs)
  (or `$AIRLEAN_BUGS_REPO`) under the affected library version (`exit 1` = `REPRODUCED`,
  `exit 0` = `NOT REPRODUCED`, `exit 2` = `CANNOT RUN`), or check any repro under `airlean check -- ...`.
- **Level 3 (GPU tests and full preflight):**
  ```bash
  scripts/preflight.sh
  .venv/bin/python -m pytest -m gpu
  ```

#### Historical interpreter matrix

Library versions used in the historical pre-migration benchmark snapshots above:

| bench key | path | libraries |
|---|---|---|
| `mlx0324`, `torch291` | `.venv` | AIRLean, MLX 0.32.4, PyTorch 2.9.1 |
| `mlx0325` | `out/venvs/mlx0325` | MLX 0.32.5 |
| `torch215` | `out/venvs/torch215` | PyTorch 2.15.0 |
| `torchnightly` | `out/venvs/torchnightly` | PyTorch 2.17.0.dev20261209 |
| `tinygrad` | `out/venvs/tinygrad` | tinygrad 0.14.0, PyTorch 2.15.0 |
| `mlxmain` / `mlxmain_irfftfix` | `out/venvs/mlxmain*` | MLX main `b38ebf4` (base / patched with `patch_main.diff` from `AIRLean-bugs/mlx-irfft-bluestein-dc-imag`) |
| `ggml` | `out/build/llama.cpp-b13115` | llama.cpp `b13115` |
| `candle` | `$AIRLEAN_CANDLE_BIN` or `out/build/candle/target/release/candle-airlean` | candle 0.11.1 (optional) |

### Kernel coverage

Static Stage B support is checked natively via `lake exe airlean-bin coveragecheck`
(`lean/AIRLean/Coverage/`).

#### Headline

Counts from the committed historical scan file
the historical `coverage-exercised.txt.gz` snapshot (pre-Lean-native coverage census).
Per the file header, this is a historical snapshot from
a scan cache of 678 files last written `2026-12-10 16:23` (most underlying recordings have since
been deleted, so it is not reproducible from `out/`); `At most analysed` is lower than `Recorded`
because 465 MLX kernels, 887 PyTorch kernels, and 74 of 182 MLX JIT slots were `catalog-only`
(recorded without buffer snapshots, never analysed):

| Library (version of the universe) | Shipped kernels | Recorded | At most analysed | Value-checked |
|---|---|---|---|---|
| MLX 0.32.5 | 19,723; JIT slots 1,142 | 2,293 (11.6%); JIT slots 182 of 1,142 | 1,828 | not measured |
| PyTorch 2.15.0 MPS | 19,455 | 2,435 (12.5%) | 1,548 | not measured |
| llama.cpp b13115 | 1,504 | 240 (16.0%) | 240 | not measured |

Historical model-level end-to-end control runs covered GGUF MoE/Mamba/Mamba2/RWKV7/Whisper,
`mlx-lm`, and HuggingFace Llama/Mixtral fp16/bf16 training, as well as `mlx-vlm`/`mlx-audio`,
`sdcpp`, `executorch`, `candle`, `ollama_mlx`, `openmm`, `cubecl`, `mnn`, `core_ai`, `webgpu`,
`mlx_swift`, `slang`, and `moltenvk`.

#### Committed support ledger

Figures from the historical `stageb-support.json` snapshot
(commit `6900fa6d`, `2026-12-17`, Apple M4 Pro / macOS 27.2, Metal toolchain `32023.922`):

| Library | Shipped kernels | Statically blocked | Supported share | Blocking constructs |
|---|---:|---:|---:|---|
| MLX 0.32.5 | 19,723 | 0 | 100.00% | — |
| PyTorch 2.15.0 MPS | 19,455 | 0 | 100.00% | — |
| llama.cpp b13115 | 1,643 | 0 | 100.00% | — |

Here `100.00%` measures **static AIR construct support only**: zero statically flagged blocking
opcodes in `coveragecheck` on Metal toolchain `32023.922` (it does not mean those kernels were
executed, analysed at runtime, value-checked, or proven bug-free). (The Headline table counts 1,504
ggml kernels parsed from 41 `.metal` files; `stageb-support.json` counts 1,643 compiled AIR kernels
across 39 compiled ggml shader files.)

Runtime value-dependent stop histogram (`tests/data/coverage/stageb-support.json`, `fixed_sampling`;
the four `scripts/ledger.py` workloads plus `torch_conv_mpp` on Apple M4 Pro / macOS 27.2):

| Workload | Library | Launches | Analysed | Apple code skipped | Value-dependent stops |
|---|---|---:|---:|---:|---|
| `mlx_tiny_lm_q4` | mlx 0.32.5 | 280 | 280 | 0 | 0 |
| `torch_tiny_lm_f16` | torch 2.15.0 | 163 | 75 | 88 | 0 |
| `torch_cnn` | torch 2.15.0 | 19 | 8 | 11 | 0 |
| `torch_conv_mpp` | torch 2.15.0 | 6 | 6 | 0 | 0 |
| `llama_s15m_q4_0` | llama.cpp/ggml b13115 | 215 | 215 | 0 | 0 |

`0` value-dependent stops covers only the non-Apple analysed subset (e.g., 88/163 launches in
`torch_tiny_lm_f16` and 11/19 in `torch_cnn` were skipped as Apple code), and does not reflect
exact-input share (for example, `tests/golden/ledger.json` records `exact_input_share: 0.079` for
`llama_s15m_q4_0`). Note also that `stageb-support.json` (`2026-12-17`, `6900fa6d`) and
`tests/golden/ledger.json` were captured at different commits, so launch counts differ slightly
(`280` vs `272` for `mlx_tiny_lm_q4`, `215` vs `190` for `llama_s15m_q4_0`, `8` vs `7` analysed for
`torch_cnn`).
