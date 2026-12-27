# Apple GPU behaviour where the Metal spec is silent

This document records measured Apple Silicon GPU behaviour beyond the Metal Shading Language (MSL) specification,
the Lean 4 semantics built on those facts, cross-generation chip differences (M1, M2, M4 Pro, M5 Pro, M6), and the
historical benchmark and coverage ledger.

- [1. Execution model](#1-execution-model)
- [2. Memory model](#2-memory-model)
- [3. Out-of-bounds access and uninitialised memory](#3-out-of-bounds-access-and-uninitialised-memory) -
[4. Arithmetic, math functions and back-end quirks](#4-arithmetic-math-functions-and-back-end-quirks)
- [5. Atomics](#5-atomics)
- [6. Limits](#6-limits)
-
[7. Metal 4 tensor ops (`matmul2d`, `convolution2d`, `cooperative_tensor`)](#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)
- [8. Textures](#8-textures)
-
[9. What the interpreter models, and the tests that check it](#9-what-the-interpreter-models-and-the-tests-that-check-it)
- [10. Open questions](#10-open-questions)
- [11. Memory access cost (performance channel)](#11-memory-access-cost-performance-channel)
- [12. Driver and compiler bug ledger (Mesa KosmicKrisp)](#12-driver-and-compiler-bug-ledger-mesa-kosmickrisp)
- [Re-detection and false-positive benchmark](#re-detection-and-false-positive-benchmark)

AIRLean's kernel semantics live natively in compiled Lean 4 (`lean/AIRLean/Sem/`, verified by 37 native suites in
`lean/CmdTest/NativeSuite*.lean` and `tests/test_airlean.py` ). Operand-dependent `APPROX` rules live in
`lean/AIRLean/Sem/ApproxRules.lean` . The 25 canonical trust-assumption IDs (`A-MEM`, `A-SIMD` , `A-CMD` ,
`A-MEASURED` , etc.) are registered in
[lean/AIRLean/Verdict/Assumptions.lean](../lean/AIRLean/Verdict/Assumptions.lean) . Per-chip profiles live in
`lean/profiles/*.json` (synced into `lean/AIRLean/Verdict/HwProfiles.lean` by `scripts/sync_hw_profiles.py` ): full
9/9 profiles on **Apple M4 Pro** (`Apple9`) and **Apple M6** (`Apple11`) on macOS 27.2 (`26B123`), **Apple M5 Pro**
(`Apple10`) on macOS 27.3 (`26C62`, `26C91` ), and partial 7/9 profiles (with `AIRLMT02` tables and live `diffexec`
) on **Apple M1** (`Apple7`) and **Apple M2** (`Apple8`) on macOS 26.7 (`25G342`) and 27.2.1 (`26B131`).

| Tag | Meaning and evidence |
|---|---|
| `MEASURED` | Measured on Apple Silicon hardware (originally Apple M4 Pro / macOS 27.2 `26B123`, Metal toolchain `32023.922`, extended across M1, M2, M5 Pro, and M6). Active hardware validation uses `airlean doctor --probes`, `lean/profiles/*.json`, `airlean-test native-suite`, and `tests/test_airlean.py` |
| `MEASURED (one-off)` | Measured once with an uncommitted script; weaker evidence |
| `DOCUMENTED` | MSL v4.1 specification, Metal Feature Set Tables, or WWDC talk |
| `REVERSE-ENGINEERED` | Asahi Linux / Mesa `src/asahi`, dougallj `applegpu`, Philip Turner `metal-benchmarks`, or published paper |
| `UNKNOWN` | Unestablished; AIRLean states its conservative assumption |

AIRLean never drops undefined behaviour solely because it is silent on M4 Pro (narrow measured ordering exceptions:
intra-SIMD lock-step, A-OBE spin-waits, and `strict_memflags` off). On unprofiled chips/OS builds or partial
profiles missing verification for a rule, source (`diffexec`, `fuzz` , `op-cpu-check` ), or `measured`
/`math_tables` tag, `verdictcheck` 's `hwGate` caps findings at `SUSPECT` . Any finding whose address, branch, or
divisor depends on an `APPROX` value caps at `SUSPECT` ; data-only dependence does not lower a tier.


## 1. Execution model

### 1.1 SIMD width and partial groups

| Fact | Tag | Evidence |
|---|---|---|
| SIMD-group width is 32 (`threadExecutionWidth = 32`, `threads_per_simdgroup = 32`). | `MEASURED`, `DOCUMENTED`, `REVERSE-ENGINEERED` | `execution.partial_threadgroups`, `applegpu` |
| Under `dispatchThreads`, edge threadgroups report actual size in `threads_per_threadgroup` (grid 100, tg 64 -> 36; 2D (20,7), tg (16,4) -> (4,3)); `dispatch_threads_per_threadgroup` keeps requested size. | `MEASURED` | `execution.partial_threadgroups` |
| In partial 2D groups, `thread_index_in_threadgroup = x + y * actual_width`, packed into SIMD-groups by linear index (4x4 edge = SIMD-group 0, lanes 0..15). | `MEASURED` | `execution.partial_threadgroups` |
| In partial SIMD-groups, `threads_per_simdgroup` stays 32; `simd_sum(1)` and `simd_ballot` see only live lanes (4 lanes -> `0xf`). `simdgroups_per_threadgroup` counts actual threads; `dispatch_simdgroups_per_threadgroup` counts requested ones. | `MEASURED` | `execution.partial_threadgroups` |

Lean models these builtins directly in `lean/AIRLean/Sem/Concrete.lean` .

### 1.2 Lock-step inside a SIMD-group

| Fact | Tag | Evidence |
|---|---|---|
| Lanes of one SIMD-group execute one instruction stream under a 32-bit exec mask (`r0l` mask stack, `if_icmp`/`pop_exec`). | `REVERSE-ENGINEERED` | `applegpu` |
| Convergent intra-SIMD store-then-load without `simdgroup_barrier` had 0 stale reads in `5.2e8` trials per variant (`volatile threadgroup`, plain threadgroup, `volatile device`) on M4 Pro (see [Section 10](#10-open-questions) for M1/M2 stale counts). | `MEASURED` | `execution.lockstep` (`ls_tg`, `ls_tg_plain`, `ls_dev`) |
| Same pattern across different SIMD-groups was stale in most reads: SIMD-groups are not lock-step with each other. | `MEASURED` | `ls_xsg` |
| Divergent odd/even arms execute sequentially in compiler-chosen order (deterministic; read arm ran first in both source orders). | `MEASURED` | `ls_div`, `ls_div_rev` |
| Deterministic shapes: sequential guarded regions run in order; arm with a collective runs first; collective after lanes 24..31 return sees fresh values; single store by all lanes to one word keeps lane 0's value; `if (l == 0) buf[0] = 5; out[l] = buf[0];` reads old value on lanes 1..31 (LLVM sinks load). | `MEASURED` | `execution.lockstep_shapes` |
| WarpDRF (`arXiv:2610.07541`) found no reconvergence mismatches on M1/M4; Metal documents no rejoin rule. | `REVERSE-ENGINEERED` | paper |

In Lean (`Sem/RaceDet.lean`, `Sem/Finder.lean` , `SimdOrder.before_ordered` in [lean.md](lean.md) ): intra-SIMD
conflicts stay `SUSPECT` and report whether accesses are convergent or in divergent arms (where GPU order can
differ from sequential evaluation). A collective orders two lanes only if both participate.

### 1.3 Forward progress

| Fact | Tag | Evidence |
|---|---|---|
| Intra-SIMD spin-wait (lane 0 sets flag, other lanes spin in opposite arm) did not deadlock in either source order (compiler scheduled store first; not guaranteed). | `MEASURED` | `execution.forward_progress` (`fp_lane*`) |
| All SIMD-groups of one threadgroup were co-resident on M4 Pro / macOS 27.2 (not spec-guaranteed before Apple11). | `MEASURED` | `fp_sg` |
| Across threadgroups there is no general progress guarantee: all threadgroups spinning on a flag set only by the last group timed out. | `MEASURED` | `all_wait_for_last`, `inter_threadgroup` |
| Sorensen et al. (OOPSLA 2021) progress litmus (32,768 TGs of 32 or 1024 threads, `2^21` spin cap): waiting for an earlier TG never failed (393,216 waits; LOBE holds), nor adjacent later TG (589,824 waits); waiting for TG `+16,384` failed 90–100%. Global spin lock (2..8,192 TGs) never starved. | `MEASURED` | `execution.progress_litmus` |
| Metal Feature Set Tables list compute shader forward progress guarantees only from Apple11. | `DOCUMENTED` | Feature Set Tables |

Lean reports device-memory spins released only by a later threadgroup as `SUSPECT` `occupancy-hang` ;
earlier-threadgroup releases are accepted under A-OBE (`lean/AIRLean/Model/Progress.lean`).

### 1.4 Barriers

| Fact | Tag | Evidence |
|---|---|---|
| Returned threads or SIMD-groups do not block `threadgroup_barrier`. | `DOCUMENTED` (MSL 6.10.1), `MEASURED` | `execution.barriers` |
| On M4 Pro (macOS 27.2), barriers match by arrival count per SIMD-group, not call site: two different `threadgroup_barrier` sites in SIMD-uniform `if`/`else` arms synchronize with each other. | `MEASURED` | `two_barrier_sites_simdgroup_uniform` |
| Divergent barriers (one SIMD-group only, 16/32 lanes, mismatched loop trip counts 2 vs 3) do not hang on M4 Pro; they pair with the next barrier or exit deterministically. | `MEASURED` | `bar_skip_sg`, `bar_lane_div`, `bar_loop` |
| Mesa emits nothing for SIMD-group-scope barriers; threadgroup barriers emit one instruction preceded by load waits. `simdgroup_barrier` visibility and exited-lane safety measured separately. | `MEASURED`, `REVERSE-ENGINEERED` | `intrinsics/simdgroup_barrier`, Mesa `agx_compile.c` |

Lean reports `barrier-divergence` per MSL 6.10.1 (exited threads do not block; early return before a barrier stays
`SUSPECT` ).


## 2. Memory model

Device-memory litmus tests across concurrent threadgroups with permuted locations under memory stress
(`memory.message_passing`, `memory.store_buffering` , `memory.tg_barrier_device` ; 163,840 trials/row on M4 Pro):

| Test (cross-TG message passing: writer stores data then flag; reader spins on flag then reads data) | Weak outcomes (`flag = 1, data = 0`) |
|---|---|
| Plain `volatile device` stores/loads | ~20% |
| `coherent(device)` plain stores/loads | ~20% |
| Plain data, relaxed atomic flag | ~31% |
| Relaxed flag + `threadgroup_barrier(mem_flags::mem_device)` both sides | ~2% |
| Relaxed flag + `atomic_thread_fence(mem_device, seq_cst, thread_scope_threadgroup)` both sides | ~32% |
| Device-scope `seq_cst` fence on reader only | ~7% |
| Relaxed store, acquire load | ~7% |
| Relaxed atomics for both data and flag (M4 Pro; see M6 in [Section 10](#10-open-questions)) | 0 |
| Plain data + device-scope `seq_cst` fence on both sides | 0 |
| `coherent(device)` data + `seq_cst` fence | 0 |
| Device-scope `seq_cst` fence on writer only (does not synchronize by spec) | 0 |
| Metal 4.1 `memory_order_release` / `memory_order_acquire` flag (`mem_flags` overload) | 0 |
| Release store, relaxed load (does not synchronize by spec) | 0 |
| Release fence before flag store + acquire fence after flag load (device scope) | 0 |
| Store buffering, relaxed atomics | ~0.6% |
| Store buffering, `seq_cst` fences | 0 |
| Same-TG device write by SG 0, read by SG 1 after `threadgroup_barrier` (`mem_none`/`mem_device`/`mem_threadgroup`) | 0 stale |

Device-wide synchronization patterns (`memory.sync_patterns`, 100 runs each):

| Pattern | Release/acquire or device fences | Relaxed atomics only |
|---|---|---|
| Decoupled look-back scan (512 TGs) | 0 wrong | every run wrong |
| Split-K semaphore (256 TGs) | 0 wrong | every run wrong (also with TG-scope fences) |
| Last-block reduction (1,024 TGs) | 0 wrong (fence or `acq_rel` counter) | every run wrong |

External evidence: GPUHarbor (ISSTA'23) observed MP, LB, SB, R, S, 2+2W weak behaviours with relaxed atomics on 26
Apple M1/M2 devices and zero coherence violations (`REVERSE-ENGINEERED`); MSL 4.8 requires `coherent(device)` for
cross-TG visibility, MSL 6.16.1 limits relaxed atomics to per-location modification order, and Metal 4.1 adds
`acquire` /`release`/`acq_rel` (`DOCUMENTED`); Mesa lowers cross-workgroup barriers to cache flushes
(`REVERSE-ENGINEERED`).

**AIRLean rules (`Sem/RaceDet.lean`, `Check/SyncRace.lean` ):**
1. Cross-TG device races, including plain data + relaxed atomic flag, are `DEFINITE` (`race-relaxed-flag` when the
   reader spins on the flag; `SUSPECT` when guarded by a schedule-dependent value such as a last-block `fetch_add`
   ).
2. Happens-before is modelled via vector clocks (stage B) and certified non-reachability `checkCutB` (witness
   replay). Device-scope release/acquire pairs or matching device-scope fences suppress false races; one-sided
   fences, TG-scope fences, and `threadgroup_barrier(mem_device)` do not synchronize. Missing `mem_device` or bare
   LLVM fences give `SUSPECT` .
3. Same-TG `threadgroup_barrier(mem_none)` orders device accesses by default on M4 Pro (`strict_memflags` off) and
   reports `SUSPECT` with `strict_memflags` on.


## 3. Out-of-bounds access and uninitialised memory

### 3.1 Device memory

| Fact | Tag | Evidence |
|---|---|---|
| Far OOB loads (`+64 B` to `+1 GiB`, `-16 KiB`, `-16 MiB`) return `0` without faulting; far OOB stores drop silently. | `MEASURED` | `oob.no_validation` (`device`) |
| Small `MTLBuffer`s sub-allocate contiguously (64 buffers of 256 B sit 256 B apart): OOB reads return neighbour bytes, OOB stores corrupt neighbours, and `a[-1]` reads neighbour data. | `MEASURED` | `small_buffer_neighbours` |
| In placement heaps, `A[len + k]` reads/writes adjacent buffer `B` even when `B` is unbound. | `MEASURED` | `adjacent_heap_buffers` |
| Under shader validation, every OOB above is reported; buffers are spaced apart so OOB reads return `0` and stores drop (suppressing visible corruption). | `MEASURED` | `oob.shader_validation` |
| Accesses before a binding offset but inside the same `MTLBuffer` read real data and are not flagged by validation. | `MEASURED` | `binding_offset_before_binding_*` |
| AGX lacks hardware bounds checks; Asahi "soft fault" mode returns `0` on unmapped loads and drops unmapped stores. | `DOCUMENTED` (WWDC20 10616), `REVERSE-ENGINEERED` (Mesa `asahi_drm.h`) | |

AIRLean models the whole `MTLBuffer` (matching validation), marks stage B device OOB as `DEFINITE` , and promotes
to `CONFIRMED` on exact-input shader validation. User-level corruption repros must run without validation.

### 3.2 Threadgroup memory

| Fact | Tag | Evidence |
|---|---|---|
| On M4 Pro (`Apple9`), threadgroup addresses wrap modulo 64 KiB (16,384 words): with `a[64]` and `b[64]`, `a[64..127]`, `a[16448]`, and `a[65600]` alias `b[0..]`. | `MEASURED` | `oob.no_validation` (`threadgroup_map`) |
| Past the whole threadgroup allocation, loads return `0` and stores drop (no cross-TG leakage observed). | `MEASURED` | `oob.no_validation` |
| Shader validation checks only the whole TG allocation; `a[64]` overwriting adjacent variable `b` is not reported. | `MEASURED` | `oob.shader_validation` (`threadgroup`) |
| AGX threadgroup offsets are 16-bit. | `REVERSE-ENGINEERED` | Mesa `agx_nir_lower_shared_bitsize.c` |

Per-variable TG OOB stays `DEFINITE` from stage B (cannot be confirmed by shader validation; message notes this).

### 3.3 Uninitialised memory

| Fact | Tag | Evidence |
|---|---|---|
| Uninitialised TG memory and thread-private stack arrays read `0` on M4 Pro / macOS 27.2 (first dispatch, after marker-filling dispatch, across 8,192 TGs). | `MEASURED` | `oob.no_validation` (`initial_contents`, `private_peek_*`) |
| Since M3, Dynamic Caching allocates registers, TG, and stack from one on-chip pool (plausible mechanism; zero-fill itself undocumented). | `DOCUMENTED` (Apple tech talk 111375) | |
| Behaviour on M1/M2 and other OS versions. | `UNKNOWN` | |

Uninitialised reads stay `DEFINITE` (UB; message notes M4 Pro reads `0` ).

### 3.4 Misaligned access

| Fact | Tag | Evidence |
|---|---|---|
| Plain loads/stores round addresses down to scalar element alignment (`uint` at `+1`/`+2` reads `+0`; `float4` at `+6` reads `+4`; `ushort` at odd offset reads even offset). 4-byte atomics at `+1..+3` hit `0..3`; at `+6` hit `4..7`. | `MEASURED`, `REVERSE-ENGINEERED` (`applegpu`) | `atomics` (`misaligned`) |
| Shader validation reports none of these. | `MEASURED` | `atomics.misaligned_validation` |
| Element-aligned vector loads are context-dependent: one `half4` at `+2` works, while four consecutive unrolled `half4` loads merge and round down to 4-byte alignment (`+2` -> `+0`, `+6` -> `+4`). | `MEASURED` | `misaligned_merged_loads` |

Sub-element-aligned accesses are `DEFINITE` `misaligned` ; element-aligned misaligned vectors stay `SUSPECT` unless
stage D confirms merged-load rounding ([analyses.md](analyses.md)).


## 4. Arithmetic, math functions and back-end quirks

GPU outputs are compared bit-for-bit against single-rounded binary64 references (with and without FTZ).

### 4.1 Basic arithmetic

Safe = `MTLMathModeSafe` / `-fno-fast-math` ; fast = default `-ffast-math` .

| Operation | fp32 safe | fp32 fast | fp16 (both) | bf16 (both) |
|---|---|---|---|---|
| `+ - *` | CR, FTZ in/out | CR + FTZ | CR, denormals kept | CR via fp32, FTZ |
| `x / y` | CR + FTZ | not CR: up to 1.74 ulp (`a * rcp(b)`) | CR | CR via fp32 + FTZ |
| `1 / y` | CR | up to 1 ulp | CR | CR |
| `sqrt` | `precise::sqrt` (`air.sqrt`): CR | `fast::sqrt`: up to 1.76 ulp | CR | via fp32 |

Evidence: `fp.arithmetic` , `fp.math_ulp` (`MEASURED`); Mesa lowering (`REVERSE-ENGINEERED`); MSL Tables 8.1/8.2
(`DOCUMENTED`). Default `mathFloatingPointFunctions` stays fast even under `-fmetal-math-mode=safe`
(`air.fast_sqrt`/`fast_rsqrt`/`fast_exp`); `-fno-fast-math` emits `air.sqrt` /`air.rsqrt` and unflagged `fdiv` .
`air.compile.denorms_disable` is emitted under every flag tested.

Back-end deviations (`MEASURED` on M4 Pro, toolchain `32023.922` ; encoded in `lean/AIRLean/Sem/ApproxRules.lean`
):

| Deviation | Observed GPU behaviour | Lean rule |
|---|---|---|
| Half constant division (`x / c`) | Lowered to `x * half(1 / c)` in fp32 and rounded once (not CR unless `1 / c` is exact; loaded `c` and fp32 stay CR) | `APPROX` when `c` folds from constants with inexact reciprocal |
| Narrow operands to fp32 `sqrt`, `rsqrt`, `1.0f / x` | Converted `half`/`bfloat` operands (`fpext`, `air.convert.f.*f32.f.*f16`, through `fneg`/`fabs`/vector ops/phis/`rint`/`floor`/`ceil`/`trunc`/`round`) are 1 ulp off on many normal halfs (`x / y`, `2.0f / x`, `-1.0f / x`, `precise::divide` stay CR) | `APPROX` |
| Half conversion of `min`/`max`/`clamp` upper bound/`select` with inexact float constant `c` | When `c` wins, the GPU rounds `c` toward zero (`2051 -> 2050`, `-65501 -> -65472`, `70000 -> 65504`, `1e-7 -> 2^-24`, `clamp(inf, c, FLT_MAX) -> 65504`) in safe and fast math; loaded `c`, multi-use float `min`, and bfloat conversion stay RNE | `APPROX` including folded constants, function/program constants, `-O0` allocas, uninlined calls, phis, selects, and converted integer selects |

### 4.2 FMA contraction

`a*b + c` as one expression emits `llvm.fmuladd` (fused unless `#pragma clang fp contract(off)` ). Separate
`fmul fast` + `fadd fast` fuses when the product has no other use (`fp32`, `half` , `bf16` ); `a / b + c` lowers to
`fma(a, rcp(b), c)` . Lean (`Sem/ApproxRules.lean`) models `fmuladd` as fused and marks contracted `fadd` /`fsub`
of inexact `fmul` or `fdiv` as `APPROX` .

### 4.3 Denormals

`MEASURED` (`fp.denormals`, identical in safe/fast math; `x = 3 * 2^-140` on M4 Pro; see M6 non-FTZ in
[Section 10](#10-open-questions) ):

| Operation | Flushed? |
|---|---|
| `x+0`, `x*1`, `fma(x,1,0)`, `x/1`, `sqrt(x)`, `2^-100 * 2^-30`, `(half)x`, `x*2^126`, `saturate(x)`, `int(x*2^149)` | Flushed (input and output) |
| `x == 0`, `x > 0` | Compares flush (`x == 0` true, `x > 0` false) |
| `fmin`, `fmax`, `abs`, `-x`, `copysign`, `clamp(x,-1,1)`, `select`, bit copy | Not flushed |
| `ldexp(x, e)` | Flushed on input and any pre-rounding result `< FLT_MIN` |
| `precise::fmod(x, y)` | Denormal `x` with normal/inf `y` returned unflushed; denormal `y` -> NaN; denormal result -> `0` |
| `dot`, `simdgroup_multiply_accumulate` (fp32, bf16) | Flushed at every step |
| `half` denormals; `bfloat -> float` | Kept |
| `bfloat` arithmetic and `float -> bfloat` | Flushed (via fp32) |

**Flush on exact value:** fp32 `*` , `/` , `fma` , `dot` , `simd_product` , fast `x * rcp(y)` , `matmul2d` ,
`simdgroup_multiply_accumulate` , `ldexp` , and bfloat `fma` flush whenever the exact value has magnitude
`< 2^-126` before rounding (`0x20000800 * 0x1FFFF000 = +0`, `fma(2^-125, 2^-125, -2^-126) = -0` ). Lean implements
this in `Sem/Float.lean` (`Float.tinyFix`) and `Sem/Tensor.lean` . Feature Set Tables document fp32 denormals
starting at Apple11.

### 4.4 fmin / fmax ties

`MEASURED` over all 81 pairs of `{+-1, +-d1, +-d2, +-0, NaN}` (`Sem/Float.lean`, `Sem/FloatProofApple.lean` ):
- NaN loses; fp32 compares after FTZ and returns winner unflushed; ties return the **second** operand (`fmax(-0,
  +0) = +0`, `fmax(+0, -0) = -0` ).
- Constants in slot 0 swap to slot 1 (`fmax(-0.0f, +0.0f) = -0.0f`), including back-end-folded constants -> ties
  with differing bits are `APPROX` unless both operands are constants, loads, or args (`Sem/ApproxRules.lean`).
- Nested saturate patterns (`fmax(fmin(x, 1), 0)`, `fmin(fmax(x, 0), 1)` , `clamp(fmin(x, 1), 0, hi)` ) lower to
  `saturate` (NaN -> `+0` ); marked `APPROX` for NaN/zero/denormal. Commutative CSE (`fmax(x, y)` + `fmax(y, x)` )
  is `APPROX` in stage D (`Sem/DiffExec.lean`).
- `clamp(x, lo, hi)` equals `fmin(fmax(x, lo), hi)` except constant `x` wins ties with `hi` (`APPROX` unless `x` is
  load/arg); `[+-0, 1]` lowers to saturate.
- `fmedian3(x, y, z)` equals `fmin_1(fmax_2(x, y), fmax_1(fmin_2(x, y), z))` (constant `x` swaps with `y` ;
  `fmedian3(NaN, NaN, z)` is `APPROX` in stage D). `fmax3` /`fmin3` are nested `fmax` /`fmin`. `simd_max`
  /`simd_min`/`quad_max`/`quad_min` return the lowest equal lane unflushed.

### 4.5 NaN

`MEASURED` (`fp.nan`, safe math): arithmetic outputs canonicalize to `0x7fc00000` (fp32), `0x7e00` (half), `0x7fc0`
(bf16); `int(NaN) = uint(NaN) = 0` ; `float <-> half` canonicalizes. Sign-bit ops (`-p`, `abs` , `copysign` )
preserve payload (except standalone half `-h` /`abs(h)` returning `0x7e00` vs folded source modifier flipping sign:
`APPROX` in stage D). Constant-folded NaNs (e.g. function constant `FN = 0xffc00001` in `fma(FN, 2.0f, x)` ) keep
sign/payload even at `-O0` . Fast math folds `x/x -> 1` , `x-x -> 0` . Lean (`Sem/Float.lean`,
`Sem/ApproxRules.lean` ) canonicalizes arithmetic/conversions and marks visible bits of arithmetic/canonical NaNs
(`bitcast` outside NaN/inf/normal bit-tests, `copysign` sign, int load of float bytes) as `APPROX` while keeping
`isNaN` exact.

### 4.6 Math functions

`MEASURED` (`fp.math_ulp`, `2^20` random inputs/fn; spec = MSL Table 8.1):

| Function | precise max ulp | fast max ulp | spec (precise) |
|---|---|---|---|
| `exp` / `exp2` / `exp10` | 1.40 / 1.44 / 1.40 | 63.3 / 1.44 / 74.8 (`x <= 88`) | 4 |
| `log` / `log2` / `log10` | 2.50 / 2.87 / 2.70 | 3.84 / 2.87 / 3.65 | 4 |
| `sin` / `cos` (`\|x\| <= 100`) | 2.62 / 2.61 | same as precise | 4 |
| `tan` | 3.94 | 4.99 | 6 |
| `tanh` | 2.52 | 19,270 near 0 (abs err `2e-7`) | 5 |
| `sinh` / `cosh` | 2.76 / 1.81 | 6,027 / 63 | 4 |
| `asin` / `acos` / `atan` | 2.74 / 2.78 / 2.78 | 3.3 / 3.4 / 3.0 | 4 / 4 / 5 |
| `asinh` / `acosh` / `atanh` | 3.88 / 2.35 / 3.74 | `inf` (large neg `x`) / 12.6 / 793,563 near 0 | 4 / 4 / 5 |
| `sqrt` / `rsqrt` | 0.5 (CR) / 0.5 (CR) | 1.76 / 0.65 | CR |
| `pow` | 1.52 | 31.8 | 16 |
| half `exp`, `log`, `sin`, `cos`, `tanh`, `rsqrt`, `exp2`, `log2` | `<= 0.5` ulp | - | 1 |

Bit-exactness (`fp.half_math_exhaustive`, `fp.math_ulp` , `fp.arithmetic` , `fp.rcp_model` ):

| Function | Correctly rounded share |
|---|---|
| half `rsqrt`, `sqrt`, `1/x` | 65,536 / 65,536 (`half x / y` computed CR on all `2^32` pairs, one-off) |
| half `exp2`, `log2`, `exp`, `log`, `cos`, `exp10`, `log10`, `sin`, `tanh` | all but 1–7 of 65,536 |
| fp32 `exp2` / `log2` (precise = fast) | 63.8% (max 1.44 ulp) / 49.0% (max 2.87 ulp) |
| fp32 `precise::rsqrt`, `precise::sqrt` | 100% on float inputs (not converted half, 4.1) |
| fp32 `fast::rsqrt` / fast `1/x` / `fast::sqrt` | 95.7% (0.65 ulp) / 89.6% (1 ulp) / 70.0–71.7% (1.76–2 ulp) |

**Hardware reciprocal (`Sem/FastDiv.lean`, cache `out/cache/rcp/` ):** on M4 Pro, fp32 fast `1/x` depends only on
the 23-bit mantissa (`-1/0/+1` ulp offset from CR, scaled by `2^-e` , FTZ); fast `x / y = fl(x * rcp(y))` . With
`--rcp` (gated on verified `allows_measured_tags && fp32_ftz` profiles in `Cmd/AirCheck.lean` ), computed-divisor
fast fp32 divisions reaching addresses, branches, or integer conversions are exact (subnormals remain unknown);
otherwise `APPROX` .

**Measured math tables (`Sem/MathTab.lean`, cache `out/cache/mathtab/` ):**
- 21 half functions (`air.<f>.f16` for `exp`
  /`exp2`/`exp10`/`log`/`log2`/`log10`/`sin`/`cos`/`tan`/`asin`/`acos`/`atan`/`sinh`/`cosh`/`tanh`/`asinh`/`acosh`/`atanh`/`sinpi`/`cospi`/`tanpi`):
  65,536 entries each (safe = fast; NaN sign context-dependent).
- fp32 `fast::rsqrt` : two `2^23` offset tables (`e` even/odd); zero/denormal -> signed `inf` , negative -> NaN,
  `+inf` -> `+0` .
- fp32 `fast::sqrt` : `fl(x * rsqrt(x))` (zero/denormal -> signed zero).
- fp32 `exp2` : fixed-point `F = floor(x * 2^23)` , `T[F mod 2^23] * 2^(F div 2^23)` (`|x| < 2^-23 -> 1`,
  `< 2^-126 -> +0` , `>= 128 -> +inf` ). `fast::exp` and `fast::exp10` compute `exp2(fl(x * c))` with
  `c = 0x3FB8AA3B` / `0x40549A78` .
- Not tabled: fp32 `log2` , precise `exp` /`exp10`/`log`/`sin`/`cos`/`tan`/`tanh`/`pow` (stay `APPROX` , bounded by
  `Sem/SpecUlp.lean` intervals where applicable).
- Fast-math rewrites (`exp(a)*exp(b)`, `exp2(a)*exp2(b)` , `sqrt(x)*sqrt(x)` , `b/sqrt(a)` , `exp(a * const)` ):
  `Sem/MathTab.lean` marks a tabled call exact only when its operand is computed (not folded or another math call,
  nor a product for `exp` /`exp10`) and no use is a division, fast product, math call, phi, or private store.

### 4.7 Conversions

`MEASURED` (`fp.conversions` + exhaustive `2^32` /`2^16` one-off checks): `float -> half` RNE (denormals -> 0,
`65520 -> inf` ; see 4.1 exception); `float -> bfloat` RNE with input FTZ (NaN -> `0x7fc0` );
`float -> int/uint/char/short` saturating truncation toward zero (NaN -> 0); `i32/u32 -> f32/f16` RNE;
`bfloat -> float` keeps NaN payload (Lean canonicalizes and marks bits unknown). Witness replay keeps all
conversions to half/bfloat unknown.

Exception (`MEASURED`): `i64 -> f16` (`air.convert` / `sitofp` ) returns `+-inf` for `65504 < |x| < 65520` instead
of RNE `+-65504` (`u64`/`i32 -> f16` return `65504` ). Lean returns the GPU value and marks it `APPROX` .

### 4.8 Back-end anomaly: float to bfloat of a uniform value

`MEASURED` (`anomalies.bf16_uniform_conversion`): `fptrunc float %x to bfloat` on a uniform value sometimes
compiles to float-to-**half** (`1.0` stores `0x3c00` instead of `0x3f80` ) across Metal 3.1–4.0 and offline
metallibs, depending on surrounding kernel code. AIR-level analysis cannot predict it (assumption `A-BACK` ); stage
D detects it via `format-signature` .

### 4.9 SIMD-group reductions and prefix operations

`MEASURED` (`Sem/Combine.lean`, `Sem/Group.lean` , bit-exact on M4 Pro): `simd_sum` , `simd_product` , and
`quad_sum` run an ascending butterfly (`d = 1, 2, 4, 8, 16`; inactive lanes contribute identity).
`simd_prefix_exclusive_{sum,product}` runs a Sklansky inclusive scan shifted by 1 lane (lane 0 gets identity,
`-0.0` for sums); inclusive = exclusive `op` lane value. fp32 results flush, including exclusive passthrough lanes.

### 4.10 Back-end anomaly: udiv / urem of a constant near `2^32`

`MEASURED` (`anomalies.udiv_constant_dividend`): 32-bit `C / d` or `C % d` (and 64-bit with 32-bit `ulong(d)` )
with literal, function-constant, or folded dividend `C in [2^32 - 128, 2^32)` produces wrong results for small
divisors `< 362` (`0xFFFFFFFF / 3 = 3579139454`, `C / {1,2,3}` wrong for all `C in [2^32 - 128, 2^32 - 2]` ).
Loaded dividends, `C <= 2^32 - 129` , signed division, and 16-bit division are exact. Lean (`Sem/ApproxRules.lean`)
computes the exact quotient and marks it `APPROX` unless the dividend is an argument or runtime memory load.

### 4.11 Random kernels: airsmith (historical)

The pre-migration `airsmith` random-kernel fuzzer generated UB-free MSL kernels and ran stage B + stage D plus
compiler differentials (`opt`: `-O0` /`-Os`/runtime; `fast` : `-ffast-math` on exact multiples of `0.25` ; `emi` :
dead-branch and coverage-guided mutations). Every back-end deviation found is encoded in
`lean/AIRLean/Sem/ApproxRules.lean` :

| Deviation | Example seed | Section | Rule |
|---|---|---|---|
| `udiv`/`urem` of constant/folded dividend `>= 2^32 - 128` (32/64-bit) | 30, 837, 200502 | 4.10 | `APPROX` unless argument or runtime load |
| `fmin`/`fmax` tie with folded constant | 284 | 4.4 | `APPROX` on ties with differing bits |
| Nested `fmin`/`fmax` with `0` and `1` compiled to saturate | 827 | 4.4 | `APPROX` for NaN, zero, denormal |
| Constant `x` in `clamp` winning tie with `hi` | 202152 | 4.4 | `APPROX` unless `x` is load/arg |
| `half(min/max)` with folded/phi/select inexact constant | 1259, 103980, 104156 | 4.1 | `APPROX` across folded/phi/int-select sources |
| fp32 `sqrt`/`1/x` of phi or `rint` of converted half | 1516, 100480 | 4.1 | `phi`, `rint`, etc. propagate narrow tag |
| Half `x / c` lowered to `x * half(1 / c)` | 300117 | 4.1 | `APPROX` unless `1 / c` is exact |
| `popcount` of computed all-ones value | 1272 | 4.12 | `APPROX` |
| `madsat` with compiler-known-zero multiplicand | 200027, 200215 | 4.15 | `APPROX` |
| Folded `1`/`-1`/`0` leaving denormal `x` unflushed; folded denormal constant | 3200, 202058 | 4.3 | `APPROX` when operand/unflushed result is denormal |
| Loop exit depending on `APPROX` value | 878 | - | Tainted branch taints registers defined in its region |

### 4.12 Back-end anomaly: popcount of a selected all-ones value

`MEASURED` (`anomalies.popcount_all_ones`): `popcount(c ? 0xFFFFFFFFu : 0u)` returns `16` (signed `-1` : `16` ;
`~0ul` : `32` ), while non-all-ones values are right. Lean (`Sem/ApproxRules.lean`) marks `popcount` of a computed
all-ones value (not constant/load/arg) as `APPROX` .

### 4.13 Integer functions and SIMD votes

`MEASURED` (bit-exact on M4 Pro): all MSL integer functions (`abs`, `absdiff` , `addsat` , `subsat` , `hadd` ,
`rhadd` , `mulhi` , `madhi` , `madsat` , `clz` , `ctz` , `popcount` , `reverse_bits` , `rotate` , `min`
/`max`/`min3`/`max3`/`median3`/`clamp`, `extract_bits` /`insert_bits`, nonzero `/` /`%`) for `char..ulong` ,
`mul24` /`mad24` (low 24 bits), and `simd_{ballot,active_threads_mask,is_first,any,all}` match Lean bit-for-bit
(`clamp` with `lo > hi` returns `hi` ; unsigned `abs` is identity).

### 4.14 nextafter, dot, sincos, all / any

`MEASURED` (bit-exact unless noted):
- `nextafter(x, y)` (fp32/half): steps bit pattern without flushing; preserves NaN `y` else NaN `x` ; `x == y`
  returns `y` .
- `dot` (`float2..4`, `half2..4` , safe/fast): forward FMA chain in element type; fp32 flushes each step. Exact.
- `floor` , `ceil` , `trunc` , `rint` , `round` , `sign` , `step` , `fdim` , `fmod` , `ldexp` , precise `sqrt`
  /`rsqrt`: CR (`round`/`sign` return `+0` on zero; `round` and fp32 `ldexp` keep NaN payload; half `ldexp` ->
  `0x7e00` ; half `fmod` returns `+0` on zero unless `x` is zero; fp32 `fmod` keeps sign of `x` ).
- `fma` (fp32/half) is CR up to overflow; `llvm.fmuladd.bf16` is fp32 FMA rounded to bf16.
- `sincos` /`fast_sincos`: `APPROX` (4.6). `all` /`any` on `bool2..4` : exact.

### 4.15 Back-end anomaly: madsat with a zero multiplicand

`MEASURED` : 16- and 32-bit `madsat(a, b, c)` returns `0` instead of `c` when the back end knows `a` or `b` is `0`
(literal, folded, `mul24(0u, x)` , range-known `0` ); 8/64-bit and runtime-computed/loaded zeros are right. Lean
(`Sem/ApproxRules.lean`) marks 16/32-bit `mad_sat` with a non-load/non-arg zero multiplicand as `APPROX` .

### 4.16 Integer division by zero

`MEASURED` (`intrinsics/int_div_zero`, no trap): `int x / 0` -> `-1` (`x > 0`), `0` (`x = 0`), `1` (`x < 0`);
`uint x / 0` -> `0xFFFFFFFF` (`0` for `x = 0` ); `x % 0` -> `x` (signed and unsigned). AIRLean reports
`div-by-zero` immediately at execution.

### 4.17 `simdgroup_matrix` load and store addresses

`MEASURED` : `air.simdgroup_matrix_8x8_{load,store}(ptr, <2 x i64> extent, <2 x i64> stride, <2 x i64> origin)`
addresses element `(row, col)` at `ptr + (col + origin.0) * stride.0 + (row + origin.1) * stride.1` in signed
64-bit arithmetic and **ignores `extent` ** (stores write all 64 elements).
`simdgroup_multiply_accumulate(d, a, b, c)` computes the ascending forward FMA chain over `k = 0..7` from `c[i][j]`
in fp32 (half for half output; bf16 rounded once from fp32; flushed each step). Lean models addresses in
`Sem/Tensor.lean` and MAC in `Sem/Combine.lean` (`Combine.mma8`); witness replay and taint monitor require `--math`
for value-dependent MAC claims.

### 4.18 Metal 4.1 packed numeric formats (FP8, FP4, UE8M0) and MX `matmul2d`

`MEASURED` on M4 Pro / Metal 4.1 (`packed.numerics`, `packed.mx_matmul2d` ; modelled in `Sem/PackedFloat.lean` and
`Sem/Tensor.lean` ):

| Format / op | Measured behaviour and Lean rule |
|---|---|
| FP8 E4M3FN (`metal_fp8_e4m3_format`) | All 256 `unpack<float>` values match OCP E4M3FN (`0x7f`/`0xff` -> `0x7fc00000`, `-0.0` preserved); `pack` RNE+saturate round-trips all 254 finites, saturates `+-Inf`/overflow to `+-448.0` (`0x7e`/`0xfe`), NaN -> `0x7f` |
| FP8 E5M2 (`metal_fp8_e5m2_format`) | All 256 `unpack<float>` values match OCP E5M2 (`0x7c`/`0xfc` = `+-Inf`, `0x7d..0x7f`/`0xfd..0xff` = `0x7fc00000`); `pack` maps NaN -> `0x7e`, `saturation_mode::none` -> `0x7c`/`0xfc`, `saturate` -> `+-57344.0` (`0x7b`/`0xfb`) |
| FP4 E2M1 (`metal_fp4_e2m1_format`) | All 16 nibbles match OCP E2M1 (low = even lane, high = odd lane); `pack` saturates `+-Inf`/overflow to `+-6.0` (`0x7`/`0xf`), NaN -> `+0.0` (`0x0`) |
| UE8M0 scales & MX `matmul2d` (`tensor_blockwise<tensor_plane_scales, ..., 32, 1>`) | `e in 1..254` scales by `2^(e - 127)` bit-exactly; `e = 0` (`2^-127`) flushes to `0.0` under FTZ; `e = 255` (`0xff`) behaves as `+Inf` on nonzero dot products and `qNaN` on zero dot products (`PackedFloat.fp8UE8M0ToF32` returns `qNaN` for `e = 255`, and `_v2`/`_v3` scaled/packed `matmul2d` stays `APPROX`). Multi-block `K = 64` MX `matmul2d` is deterministic: FP4 `e2m1 x e2m1 -> f32` is `0` ULP vs exact `f64->f32`, while FP8 (`e4m3`, `e5m2`, `half x e4m3`) differs by `21..2144` ULP (`APPROX`) |


## 5. Atomics

| Fact | Tag | Evidence |
|---|---|---|
| Device `atomic_float` `fetch_add`/`fetch_sub`: fp32 RNE with FTZ (safe and fast); cross-thread order is nondeterministic. | `MEASURED` | `atomics` (`float_add`) |
| Device `atomic_float` compare-exchange compares raw IEEE bit patterns (`+0.0 != -0.0`, NaN bitwise). | `MEASURED` | `atomics.float_cmpxchg` |
| `threadgroup atomic_float` does not compile (device-only in MSL). | `MEASURED`, `DOCUMENTED` | |
| `atomic_ulong` `max`/`min` compile and work on M2/M4 Pro/M5 Pro/M6 (unsupported on M1); `fetch_add` does not compile. | `MEASURED` | `atomics` (`atomics64`) |
| No float atomic opcode in AGX ISA; PyTorch `c10/metal/atomic.h` emulates 1/2-byte/half/bf16 via 32-bit CAS and int64 add as two 32-bit adds with carry (not 64-bit atomic). | `REVERSE-ENGINEERED` | Mesa `agx_opcodes.py`, PyTorch |

Stage A skips nondeterminism on kernels with atomics; Lean models float atomic add/sub as fp32+FTZ and flags
PyTorch-style two-word int64 atomic adds as `SUSPECT` `atomic64-emulation` .


## 6. Limits

| Fact | Tag | Evidence |
|---|---|---|
| M4 Pro (macOS 27.2, 48 GB unified, `recommendedMaxWorkingSetSize` ~37.4 GiB): `maxThreadsPerThreadgroup = 1024`, `maxThreadgroupMemoryLength = 32,768`, `maxBufferLength = 28.08 GiB` (`30,150,672,384` B), Apple1–9, Metal 4. | `MEASURED`, `DOCUMENTED` | `limits` (`device`) |
| Grid x-axis `>= 2^32` threads **wraps mod `2^32`** silently: only `((N * T) mod 2^32) / T` TGs run (`2^26+3` groups of 64 ran 3; `dispatchThreads(2^32+64)` ran 1). 2D grids `> 2^32` total with each axis `< 2^32` ran completely. | `MEASURED` | `limits` (`grid`) |
| `tpt > maxTotalThreadsPerThreadgroup` or `> 1024` **skips the dispatch silently** (status Completed, no error). | `MEASURED` | `hazards.limits` |
| Dynamic TG memory works up to 64 KiB on M4 Pro/M5 Pro/M6 (48 KiB on M1/M2); at 96/128 KiB on M4 Pro, 16,384 words corrupt per TG with no error (16 KiB static + 24 KiB dynamic works; `> 64 KiB` skips on M5 Pro and panics `AGXk` on M6). | `MEASURED` | `hazards.limits` |
| Wild device loads/stores complete with status Completed even with validation layers enabled (no deterministic `MTLCommandBufferStatusError` trigger other than GPU timeout). | `MEASURED` | `hazards.gpu_error` |
| Unbound `[[buffer(k)]]` in a fresh CB passes `0x0`, but in a second compute encoder of the **same** CB it leaks the earlier encoder's buffer pointer/bytes (`p != nullptr` true). `setBuffer:nil` clears to `0x0`. `MTL_DEBUG_LAYER=1` reports `missing Buffer binding at index <k>` for both. | `MEASURED` | `oob.unbound_buffer` |

Lean (`Verdict/Select.lean`, `Verdict/Guards.lean` , `Hazard/HazardRules.lean` ): grid axis `>= 2^32` is `DEFINITE`
`launch-limit` (`grid-axis-wrap`); `tpt` over limit is `DEFINITE` (`CONFIRMED` via sentinel replay); TG memory
`> 32 KiB` is `SUSPECT` up to profile `tg_limit` (48/64 KiB) and `DEFINITE` above.

### Dispatch ordering measurements

Metal 3 dispatches (`hazards.ordering`, 50 runs/row on M4 Pro; WAR/WAW match RAW):

| Setup | Tracked | Untracked |
|---|---|---|
| One concurrent compute encoder, no barrier | 50/50 stale | 50/50 stale |
| Concurrent encoder + `memoryBarrierWithScope:` (buffers or textures) or `memoryBarrierWithResources:` (same or other buffer) | 0 | 0 |
| One serial compute encoder; two encoders of one CB (with/without fence); two concurrent encoders | 0 | 0 |
| Two CBs of one queue, no sync | 0 | 50/50 stale |
| Two CBs of one queue + `encodeSignalEvent` / `encodeWaitForEvent` | 0 | 0 |
| Two queues, no sync | 1/50 stale | 50/50 stale |

Blits vs dispatches (`hazards.ordering_blits`, 50 runs/row, two CBs, no sync):

| Setup | Blit 2nd, tracked | Blit 2nd, untracked | Blit 1st, tracked | Blit 1st, untracked |
|---|---|---|---|---|
| Two CBs, one queue | 0 | 50/50 | 0 | 0 |
| Two queues | 1–5/50 | 50/50 | 50/50 | 47–50/50 |

Tracked pass edges (`hazards.tracked_pass_edge`, 50 runs): two CBs on one queue sharing any tracked buffer `T`
where at least one binds `T` non-`const` (even without writing) order all dispatches of both passes; `const` -only
sharing does not order untracked `U` .

Indirect command buffers (`hazards.ordering_icb`, 50 runs, tracked/untracked, RAW/WAR/WAW; `I` = ICB command, `D` =
dispatch, `I|I` = two `executeCommandsInBuffer` calls):

| Sequence | Concurrent encoder | Serial encoder |
|---|---|---|
| `II` (one execute call) | 50/50 | 50/50 |
| `II` (2nd with `setBarrier`) | 0 | 0 |
| `I\|I` (two execute calls) | 50/50 | 0 |
| `ID`, `IDI`, `IID` | 49–50/50 | 0 |
| `DI`, `DID`, `DII` | 0 | 0 |

Metal 4 ordering (`hazards.ordering_mtl4`, 50 runs on M4 Pro, default tracked `MTLBuffer` s; Metal 4 has no
automatic hazard tracking):

| Setup | RAW | WAR | WAW |
|---|---|---|---|
| One `MTL4ComputeCommandEncoder`, no barrier | 50/50 | 50/50 | 50/50 |
| One encoder + `barrierAfterEncoderStages:` (`vis = None` or `Device`) | 0 | 0 | 0 |
| Two Metal 4 encoders in one CB, no barrier/fence | 50/50 | 50/50 | 50/50 |
| Two Metal 4 encoders + `q_barrier` (`vis = None` or `Device`) or fence | 0 | 0 | 0 |
| Two Metal 4 CBs on one queue (same or separate commit), no barrier | 50/50 | 49–50/50 | 50/50 |
| Two Metal 4 CBs + consumer/producer `q_barrier` (`vis = Device`) | 0 | 0 | 0 |
| Two Metal 4 queues, no event | 50/50 | 50/50 | 50/50 |
| Two Metal 4 queues + `signalEvent`/`waitForEvent` | 0 | 0 | 0 |

Lean (`lean/AIRLean/Hazard/HazardRules.lean`, `CmdOrder.lean` , `airlean-bin hazardcheck` ) promotes
`dispatch-race` to `DEFINITE` only on measured overlapping relations (concurrent encoder without barrier,
`cross-encoder-mtl4` , `icb-call` , untracked/Metal 4 cross-CB or cross-queue; WAR/WAW-only uses preview rule
`dispatch-race-war-waw` ). Partial barriers, `vis = 0` barriers, partial Metal 4 fences, Metal 3 cross-encoder,
mixed Metal 3/4, tracked cross-queue (1/50), two blits, blit-first same-queue, and `D` before `I` stay `SUSPECT` .
GPU-encoded ICBs (`MTLIndirectComputeCommand` lacks getters) stay "cannot check".


## 7. Metal 4 tensor ops (`matmul2d`, `convolution2d`, `cooperative_tensor`)

`MEASURED` (`tensor` probe; implemented natively in `lean/AIRLean/Sem/Tensor.lean` and proved in
`Sem/TensorProof.lean` ).

**AIR interface:** `MetalPerformancePrimitives` lowers to externally defined symbols:
- `__tensorops_impl_matmul2d_op_run_cooperative_<L>_<R>_<D>[_v2|_v3]` (`_v3` = Xcode 27.3 ABI; 20-byte `desc*` with
  `m, n, k, transpose_left, transpose_right, relaxed_precision, mode` ; dynamic `k` = `-1` or `2^31-1` ; `_v2`
  /`_v3` add scale type, two block sizes, and two static extents).
- Descriptors: `air.get_descriptor_size_tensor` ,
  `air.init_strided_private_tensor.{i8,i16,i32,i64}.{global,local,constant,private}` , `get_extent` , `slice` ,
  `get_data_pointer` . Innermost-first extents/strides; `Tensor.ofCode` maps `0..8` (`f32..u32`), `16/17/20/21`
  (`int2b/uint2b/int4b/uint4b`), plus Metal 4.1 FP8/FP4/UE8M0 codes. `Tensor.ofMpp` maps cooperative helper MPP
  dtype tags (`float | 0x10000000`, `sint | 0x20000000` , `uint | 0x30000000/0x40000000` , `bf16 = 0x90000010` ,
  `UE8M0 = 0x50000008` ).
- Cooperative helpers:
  `__tensorops_impl_matmul2d_op_cooperative_tensor_{init,num_elements,data_size,is_valid_element,get_coordinate,get_element_pointer,load_dv_<T>,store_dv_<T>}`
  .

**Apple9 (M4 Pro) fragment layout & numerics:**
- Within each 8x8 block, lane `l` owns horizontal pair `(row, col)` and `(row, col+1)` where `qid = l/4` ,
  `row = (qid & 4) + (l/2) % 4` , `col = (qid & 2)*2 + (l % 2)*2` (matching `simdgroup_matrix` ). SIMD-groups form
  a shape-dependent block grid `(gr, gc)` .
- Bit-exact on M4 Pro (`exactTypes` / `convExact` in `Sem/Tensor.lean` ): `f32x f32 -> f32` ,
  `f16 x f16 -> f32/f16` , `bf16 x bf16 -> f32/bf16` , all 6 mixed `f32` /`f16`/`bf16` -> `f32` , `i8` /`u8` ->
  `i32` (`relaxed_precision` identical). Sequential fp32 FMA over `k = 0..K-1` from `C` (or `0` ), rounded once,
  FTZ each step, `0x7fc00000` NaN; out-of-extent elements read `0` and are not accessed.
- Launch contract (`MPPTensorOpsMatMul2d.h`): mismatched SIMD-group count reports `launch-limit`
  (`tensor-op-scope`); non-uniform entry reports `barrier-divergence` (`tensor-op-uniform`).
- Framework usage: MLX 0.32.4 dispatches `*_nax` only on Apple10+ (M5); PyTorch 2.15 uses MPP tensor ops on M4
  (SDPA prefill, `grouped_mm` , `_int_mm` , `scaled_mm` , `conv1d` /`conv3d`, linalg).

**`convolution2d`:** lowers to `__tensorops_impl_convolution2d_op_run[_cooperative]_...` (76-byte descriptor,
rank-4 NHWC/HWIO innermost-first, whole-TG scope). Sequential fp32 FMA over `ky, kx, c` (padding taps read weights
so `0 * inf = NaN` ). Cooperative destinations tile 8-position `pw x ph` blocks (`pw = max 2^k <= min(W, 8)`) x 8
channels round-robin across SIMD-groups. Ragged tensor destinations (`5x3`, `7x7` , `14x14` ) or empty-position
cooperative stores write past the destination (`SUSPECT` `oob-write` , Apple code).

**AIRLean:** `Sem/Tensor.lean` models descriptors in thread memory so out-of-bounds descriptors/slices produce
`DEFINITE` OOB/races. Verified M4 Pro/M5 Pro combinations are exact; non-cooperative `matmul2d` , `_v2` /`_v3`
FP8/FP4/UE8M0 scales, unmeasured grids/types, unverified NAX layouts, and mismatched `K` stay `APPROX` . Findings
carry source `tensor-op` (graduated from `--preview` ; replayed by `airlean-check` ); stage D caps tensor-op
mismatches. Unsupported stops: multi-SG cooperative inputs, legacy `cooperative_destination_tensor_*` , non-rank-2
`matmul2d` (except conservative rank-1 dynamic-`k`).

### 7.1 NAX (Apple10/Apple11) layout probe and promotion checklist

On Neural Accelerator GPUs (`Apple10` M5 Pro, `Apple11` M6), `tensor_nax` is `true` and low-precision `matmul2d` /
`convolution2d` paths use 16x16 NAX cooperative tiles (`fragNax`: `q = lane >> 2` ,
`fr = (q & 4) + ((lane >> 1) % 4)` , `fc = (q & 2) * 4 + (lane & 1) * 4` , with `dr in {0, 8}` and `dc in {0..3}`
per 16x16 block; `simdgroup_matrix_mapping_fraction = 0.25` vs `1.0` ), while any path with an `f32` input
(`f32xf32->f32`, `f32xf16->f32` , `f16xf32->f32` , `f32xbf16->f32` , `bf16xf32->f32` ) keeps Apple9's 8x8
`simdgroup_matrix` layout (`1.0`).

On Apple M5 Pro (`Apple10`, macOS 27.3 `26C91` ), NAX layouts measured 100% bit-exact across all 27
`cooperative_tensor` shape/grid cases (including idle SIMD-groups on `64x32` over 8 SIMD-groups where grid `(2, 4)`
gives `capacity = 16` with SGs `2, 3, 6, 7` holding `0` valid elements), all 13/13 `matmul2d` destination dtype
triples (`f16`/`bf16`/`i8`/`u8` -> 16x16 NAX; any `f32` input -> 8x8), cooperative left/right inputs (`op = 0, 1`,
10/10 cases), Metal 4.1 FP8/FP4 (`fp8e4m3`, `fp8e5m2` , `fp4e2m1` -> `f32` , 6/6 cases -> 16x16 NAX), all 10
`convolution2d` shape/grid cases (`pw = 2 ^ log2(min W 16)`, `ph = 16 / pw` , `dr in {0, 8}` , 16-channel tiles),
and all 9/9 `convolution2d` dtype triples (`f16`/`bf16`/`i8`/`u8` -> 16x16 NAX; `f32xf32->f32` -> 8x8).
`lean/AIRLean/Sem/Tensor.lean` implements `layoutNax` and `convLayoutNax` (injectivity proved in
`Sem/TensorProof.lean` ), verified live on M5 Pro via `diffexec` (44/44 cases, 0 mismatches). Both
`apple-m5-pro-macos-27.3-26c62.json` and `apple-m5-pro-macos-27.3-26c91.json` set
`nax_coop_tensor_layout_verified: true` and `nax_conv2d_layout_verified: true` . Unmeasured mixed/packed inputs
fail closed (`LayoutMode.unmeasuredNax` -> `APPROX` ).

On Apple M6 (`Apple11`) and unprofiled NAX chips, `apple-m6-macos-27.2-26b123.json` keeps both NAX layout flags
`false` until measured with the probe below.

Portable NAX probe command (Apple10/Apple11 Mac):

```bash
.venv/bin/python eval/research/probes/tensor.py --nax -o /tmp/nax_tensor_probe.json
```

Flags: `--dry-run` (metadata and matrix only), `--only coop|conv2d` , `--full-dump` (all threads vs SG 0 + lane 0
of every SG), `--force` (run on non-NAX Apple7/8/9; otherwise exits `0` with `"status": "skipped_non_nax"` ).

Expected JSON schema (`schema_version: 1`, `probe: "nax_tensor_layout"` ):
- `host` : `chip` , `family` , `family_number` , `macos` , `os_build` , `is_nax` , `metal_available` .
- `cooperative_tensor` : `(R, C, nsg, lane, elem_idx) -> (row, col)` across 27 shapes (`16x16`..`128x64`) and
  `nsg in {1, 2, 4, 8}` (`f16xf16->f32` plus `f32` /`bf16`); `summary` reports `all_invariants_ok` ,
  `tile_16x16_periodic_all_f16` , `base_tile_16x16_f16` , `deduced_sg_grids_16x16` ,
  `simdgroup_matrix_mapping_fraction_f16_16x16` , `lean_table_ready` .
- `convolution2d` : `(o, x, y, n, valid)` and `cT.store` across 10 aligned/ragged (`8x5x3x1`)/multi-batch (`N=2`)
  cases and `nsg in {1, 2, 4, 8}` ; `summary` reports `all_invariants_ok` , `apple9_conv_layout_match_min` ,
  `lean_table_ready` .
- `profile_hooks_recommendation` : keeps both flags `false` until promoted.

Promotion checklist (M5/M6 hardware):
1. Capture `.venv/bin/python eval/research/probes/tensor.py --nax --full-dump -o /tmp/nax_tensor_probe.json` and
   verify `status == "ok"` , `cooperative_tensor.summary.all_invariants_ok == true` ,
   `convolution2d.summary.all_invariants_ok == true` .
2. Encode verified `base_tile_16x16_f16` , `deduced_sg_grids_16x16` , and/or `convolution2d` mappings in
   `lean/AIRLean/Sem/Tensor.lean` gated behind NAX-verified profile flags so unverified shapes/chips stay `APPROX`
   .
3. Run `airlean-test native-suite` , `tests/test_airlean.py` , and live GPU checks on the target machine with 0
   mismatches and 0 false positives.
4. Enable `nax_coop_tensor_layout_verified` / `nax_conv2d_layout_verified` only in measured
   `lean/profiles/<slug>.json` profiles (never when `tensor_nax` is `false` ), then run
   `.venv/bin/python scripts/sync_hw_profiles.py` .
5. Verify `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean && cd ..` ,
   `python3 scripts/audit.py --forbidden lean` , `.venv/bin/python scripts/sync_hw_profiles.py --check` , and
   pytest.


## 8. Textures

| Fact | Tag | Evidence |
|---|---|---|
| MLX (0.32.4/HEAD) and PyTorch's embedded Metal libraries contain no texture intrinsics (PyTorch MPS texture use is inside Apple MPS/MPSGraph). | `MEASURED (one-off)` | AIR grep |
| Out-of-range texture accesses are defined since MSL 2.2: writes ignored; reads return `0` with alpha `0` (alpha format) or `1` (no alpha). Confirmed on buffer-backed 2D textures (row padding, past height, mip 1); validation reports none. | `DOCUMENTED`, `MEASURED (one-off)` | MSL 2.2–4.1 |
| `read`/`write` across 36 formats (`R`/`RG`/`RGBA` x 8/16-bit unorm/snorm/uint/sint, 16f, 32u/s/f): unorm/snorm reads round `c / max` once; writes map NaN -> 0, clamp, RNE; 8/16-bit int writes saturate; `f32 -> R16Float` rounds **toward zero** (overflow -> `65504`, `inf` kept, NaN -> `0x7e00`); `f16 <-> f32` drops NaN payload; `f32 -> f16` read is RNE; missing channels read `0`, alpha `1`. | `MEASURED` | Exhaustive GPU checks |

Lean (`Sem/Texture.lean`, `Check/Texture.lean` ) models `read` , `write` , texture atomics, size queries,
`is_null_texture` , and `fence` across 1D/1D-array/2D/2D-array/3D/buffer/cube/cube-array/MS textures (including
sRGB, BGRA, packed, depth). Only 2D textures backed by a bound buffer have known texels (others read tainted;
writes taint backing bytes). Out-of-range coordinates report `SUSPECT` `oob-read` /`oob-write`; `sample` /`gather`
are `APPROX` . Intra-TG texture races (`race-texture`) reach `DEFINITE` when inputs are exact and witness-replayed.


## 9. What the interpreter models, and the tests that check it

| Rule | Sec. | Lean module (`lean/AIRLean/`) | Verification |
|---|---|---|---|
| `fmin`/`fmax`, `clamp`, `fmax3`/`fmin3`, `saturate`, `fmedian3` ties and FTZ | 4.4 | `Sem/Float.lean`, `Sem/FloatProofApple.lean`, `Sem/Concrete.lean` | `airlean-test native-suite`, `floatcheck` |
| `fabs`/`copysign` sign-bit semantics; bfloat via fp32 FTZ; flush on exact value (`Float.tinyFix`) | 4.3, 4.5 | `Sem/Float.lean`, `Sem/FloatProofApple.lean`, `Sem/Tensor.lean` | `airlean-test native-suite`, `floatcheck` |
| SIMD butterfly reductions & Sklansky prefix ops, lowest-lane ties | 4.9 | `Sem/Combine.lean`, `Sem/Group.lean` | `airlean-test native-suite`, `grouptest` |
| NaN canonicalization; visible arithmetic NaN bits `APPROX`; back-end deviations (`ApproxRules`) | 4.1–4.15, 12 | `Sem/Float.lean`, `Sem/ApproxRules.lean`, `Sem/Concrete.lean` | `airlean-test native-suite` |
| Index-path fast `fdiv`, measured math tables, sound ULP intervals, packed FP8/FP4/UE8M0 | 4.6, 4.18 | `Sem/FastDiv.lean`, `Sem/MathTab.lean`, `Sem/SpecUlp.lean`, `Sem/PackedFloat.lean` | `airlean-test native-suite` |
| Release/acquire atomics & device fences; intra-SIMD `SUSPECT` rules; TG/uninit messages | 1.2, 2, 3 | `Sem/RaceDet.lean`, `Check/SyncRace.lean`, `Sem/Finder.lean`, `Sem/RulesDefs.lean` | `airlean-test native-suite`, `tests/test_airlean.py` |
| Grid-axis wrap, launch limits, occupancy-hang, emulated int64 atomics | 1.3, 5, 6 | `Verdict/Guards.lean`, `Hazard/TraceExtract.lean`, `Model/Progress.lean`, `Check/Replay.lean` | `airlean-test native-suite`, `tests/test_airlean.py` |
| `simdgroup_matrix`, Metal 4 `matmul2d`/`convolution2d`, textures & texture races | 4.17, 7, 8 | `Sem/Combine.lean`, `Sem/Tensor.lean`, `Sem/TensorProof.lean`, `Sem/Texture.lean`, `Check/Texture.lean` | `airlean-test native-suite` |

Unmodelled: per-SIMD-group barrier arrival counting (1.4), exact fast `fdiv` off index paths, `arcp` , untabled
fp32 `fast::rsqrt` , commutative `fmin` /`fmax` CSE, and `fmedian3(NaN, NaN, z)` .


## 10. Open questions

### Cross-generation Apple Silicon measurements (M1, M2, M4 Pro, M5 Pro, M6)

Probes, live GPU canaries, and exhaustive $2^{32}$ fp32 / $2^{16}$ fp16 math-table checks across AWS EC2
`mac2.metal` (M1) and `mac2-m2.metal` (M2) on macOS 26.7.3 (`25G342`) & 27.2.1 (`26B131`), M4 Pro on macOS 27.2
(`26B123`), M5 Pro on macOS 27.3 (`26C62`, `26C91` ), and M6 on macOS 27.2 (`26B123`):

| Behaviour | M1/M2 (`Apple7`/`8`) 26.7 & 27.2 | M4 Pro (`Apple9`) 27.2 | M5 Pro (`Apple10`) 27.3 | M6 (`Apple11`) 27.2 | AIRLean rule |
|---|---|---|---|---|---|
| FP32/BF16 subnormals under `denorms_disable` | FP32 **FTZ**; software BF16 no input FTZ (NaN->`0x7fff`/`0xffff`) | FP32 & BF16 **FTZ** (NaN->`0x7fc0`) | FP32 & BF16 **FTZ** (same as M4 Pro) | **NO FTZ** (`fp32_ftz: false`): gradual underflow everywhere | Per-profile `fp32_ftz` (`HwProfiles.lean`, `MathTab.lean`, `Check/Machine.lean`); `float->bf16` subnormal/NaN `APPROX` |
| Fast SFU ULP bounds | `fast_{log*,sin,cos,tan}` up to 14.48M ULP / `inf` | Tight | Matches M4 Pro | Matches M4 Pro | `SpecUlp.lean` returns `none` on f32 `fast_{log*,sin*,cos*,tan*,*h}`; `fast_{exp*,pow*}` keep finite bounds; all `precise` fns keep sound bounds |
| Dynamic TG memory cliff | **48 KiB** (`65536 B`: 4/512 mismatches) | **64 KiB** (0 mismatches) | **64 KiB** (`> 64 KiB` skipped) | **64 KiB** (`> 64 KiB` panics `AGXk` at `agxk_usc_priv_mem_pool_sma.cpp:826`) | Per-profile `tgMemoryWorks` (`HwProfiles.lean`, `Guards.lean`, `HazardRules.lean`) |
| Hardware math tables | Negative `exp2` differs on 60,991,094/$2^{32}$ (`exp2(-1.0f) = 0x3efffffe`); half/rsqrt/sqrt 0/$2^{32}$ (`AIRLMT02` `163c4d59...`) | 0/$2^{32}$ FTZ (`AIRLMT01` `cf56e876...`) | 0/$2^{32}$ FTZ (`AIRLMT01` `cf56e876...`) | 0/$2^{32}$ non-FTZ (`AIRLMT03` `7eceb344...`, same LUT bytes + subnormal `clz`) | `MathTab.lean` supports `AIRLMT01` (FTZ), `AIRLMT02` (no `exp2`), `AIRLMT03` (non-FTZ) |
| Metal 4 `matmul2d`/`cooperative_tensor` | Unavailable 26.7; 27.2: 8x8 (`1.0`), 13/13 `exactTypes` bit-exact | 8x8 (`1.0`), 13/13 bit-exact | **NAX** verified: 16x16 (`0.25`) for low-prec (27/27 shapes, 13/13 dtypes, 10/10 coop inputs, 6/6 FP8/FP4, 10+9 conv2d, 44/44 live `diffexec`), 8x8 for `f32` inputs; 5 half/bf16 value combos non-bit-exact | **NAX** unverified: 16x16 (`0.25`), 5 half/bf16 combos non-bit-exact | `Tensor.lean` checks `Port.nax` (`exactTypesFor`/`convExactFor`, `layoutNax`/`convLayoutNax`, Xcode 27.3 `_v3`, fail-closed `APPROX`) |
| Convergent intra-SIMD tg (`ls_tg`/`ls_tg_plain`) | 10,331/3,064 (M1), 2,102/3,364 (M2) stale | 0 stale | 0 stale | 0 stale | Same-SIMD races stay `SUSPECT` |
| Uniform `float -> bf16` anomaly | Not reproduced (software BF16) | Reproduced | Reproduced | Reproduced | `format-signature` verified on M4 Pro/M5 Pro/M6; capped on M1/M2 |
| Message passing (`plain+relaxed` / `relaxed`) | 0/163,840 weak (SB: 126 M1 / 143 M2) | 51,335/163,840 (SB: 903; relaxed: 0) | 48/163,840 (SB: 1,104; relaxed: 0; `corr`: 4,853) | 116,486/163,840 (SB: 0; relaxed: 2; `corr`: 4,734) | `race-relaxed-flag` verified on M4 Pro/M5 Pro/M6; capped on M1/M2 |
| 64-bit `ulong` atomic min/max | M1 unsupported; M2 supported | Supported | Supported | Supported | Recorded in profiles |
| Shader validation log format | `Invalid <space> <op> at offset N, executing kernel function` (26.7) / framed (27.2) | `Invalid <op> in '<space>' address space ... executing compute function`, `====`-framed | Same as M4 Pro | Same as M4 Pro | Both parsed in `Verdict/StageA.lean` and `Native/Pipeline.lean` |

Remaining open items: M3 (`Apple9`) profile (`airlean doctor --probes`,
[compat.md](compat.md#adding-a-new-apple-silicon-chip-or-macos-build) ); hardware algorithms for fp32 `log2`
/`sin`/`cos`; unmeasured tensor-op grids and `convolution2d` OOB writes; exact trigger of uniform `float -> bf16`
(4.8); stronger `corr` probe; half `fneg` /`fabs` folding and commutative `fmin` /`fmax` CSE conditions.


## 11. Memory access cost (performance channel)

Counts reported by `airlean perf` (`perf-access`, never affects correctness findings; M4 Pro medians of 5 runs):

| Lane stride (floats, 64 MiB streaming load) | 1 | 2 | 3 | 4 | 8 | 16 | 17 | 32 | 33 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|
| 64-byte segments per SIMD access | 2 | 4 | 6 | 8 | 16 | 32 | 32 | 32 | 32 | 32 |
| Relative time vs stride 1 | 1.0 | 1.6 | 2.1 | 2.7 | 5.1 | 9.5–10.0 | 9.9–10.1 | 10.4–10.5 | 10.3–10.7 | 11.4–11.6 |

Time scales linearly with distinct 64-byte segments up to 32 (one per lane); `perf-access` reports segments per
SIMD access, minimum segments (`ceil(bytes/64)`), and uncached unique segments per barrier epoch. For TG memory
(160 TGs x 1024 threads x 4096 loads), strides 32 and 64 (every lane hitting the same word mod 32) were slowest by
a wide margin; `perf-access` reports only that pattern, leaving bank conflicts/occupancy to Xcode (`export
--gputrace`).


## 12. Driver and compiler bug ledger (Mesa KosmicKrisp)

Compute-relevant Mesa KosmicKrisp workarounds audited on Apple M4 Pro / macOS 27.2 (`26B123`), toolchain
`32023.922` :

| Workaround | Bug class | M4 Pro / macOS 27.2 | AIRLean rule / impact |
|---|---|---|---|
| `KK_WORKAROUND_18` | Stale device read after barrier/fence in MP (macOS 26.x, fixed in 27) | Not reproduced (5,120/5,120 fresh) | Device release/acquire fence ordering holds |
| `KK_WORKAROUND_19` | TG register spill reading 0 under indirect dispatch (`FB25516856`, M1/M2) | Not reproduced (0/512 on M4 Pro, M1, M2) | No change |
| `KK_WORKAROUND_15` | `device volatile coherent(device)` load miscompile (macOS 27.0 beta) | Not reproduced (0/64, `--diffexec` clean) | No change |
| `KK_WORKAROUND_14` | Folding `NaN * 0.0` or `0.0 < abs(NaN)` under `MTLMathModeRelaxed` (without `nnan`) | **Reproduced** (`0.0f < abs(NaN) -> 1` in relaxed; `NaN * 0.0` kept; safe returns `0`) | `Sem/ApproxRules.lean` and `Sem/DiffExec.lean` mark relaxed/fast `fcmp` on NaN as `APPROX`; safe stays exact |
| `KK_WORKAROUND_9` | Loop sole-`break` reconvergence (`if (simd_is_first()) { ballot = simd_ballot(true); break; }` -> `0xFFFFFFFF`) | **Reproduced** (all 32 lanes see `0xFFFFFFFF`) | Post-dominator reconvergence model already agrees bit-for-bit (256/256 bytes); no change |


## Re-detection and false-positive benchmark

> **Lean-native migration note:** The historical Python benchmark, fuzzer, and target-harness runners
> (`airlean/dev/`, `airlean/targets/` , `airlean/fuzz/` , `eval/` ) were retired when AIRLean migrated to its
> compiled Lean 4 engine. The empirical measurements below preserve those historical snapshots; active verification
> runs via `cd lean && lake exe airlean-test native-suite` (37 compiled Lean suites) and `tests/test_airlean.py` .

Three historical campaigns were recorded on Apple M4 Pro (20 GPU cores, 48 GB), macOS 27.2 (`26B123`), Python
3.12.7:
1. **Re-detection:** regression pass rate on 42 of 49 [bugs.md](bugs.md) entries plus 30 fixed-twin controls
   (measures regression re-detection, not blind recall).
2. **Planted defects:** single defects injected into 64 random UB-free kernels and their fixed twins.
3. **Held-out historical bugs:** blind recall on 55 upstream-fixed bugs in llama.cpp/ggml, MLX, and PyTorch MPS
   that AIRLean did not choose.

### Baselines and snapshots

Two historical committed baselines (fixed sampling, single process) pinned verdicts across runs: the GPU gate (55
cases: 25 bugs, 30 controls) and the 4-workload inference ledger (tiny Llama in MLX and PyTorch MPS, PyTorch CNN,
llama.cpp `stories15M q4_0` ).

#### Snapshot format

Format 1, frozen ([compat.md](compat.md#stability)); read by `airlean selftest` . One JSON object per case:
- `case` : case name.
- `launches` : list of entries keyed by unique `launch` , carrying any of `kernel` , `status` , `inputs_exact`
  (bool), `not_analysed` (reason or null), `time_limited` (bool), `findings` (`{kind, tier, kernel, line}` plus
  `where` for hazards), `nondeterministic` , `definite_found` (bool, racy cases), and `tier` /`kind`/`known`
  (fuzz/probes).

Comparison matches by `launch` and compares all keys except `time_limited` , `nondeterministic` , and outcomes of
time-limited launches. Adding keys is compatible; semantic changes would set `"format": 2` . Contract and
regression fixtures are checked by `tests/test_airlean.py` .

### Method

42 of 49 [bugs.md](bugs.md) rows had benchmark cases (8/8 Section A, 34/41 Section B; excluded: `B-mlx5060` ,
`B-mlxlm2010` , `B-mlxlm2172` , `B-torch200736` , `B-torch200789` , `B-ggml32621` , `B-tinygrad-assign` ).
Detection paths:

| Path | Execution | Detection criterion |
|---|---|---|
| `fuzz` | Differential fuzzer + triage (3/3, CPU check, minimization, fresh repro, known-bug label) or metamorphic oracle | `CONFIRMED` attributed to bug |
| `san` | Short program recorded + `airlean analyze` (stages A/B, lint, hazards) | `CONFIRMED`/`DEFINITE` of expected kind/kernel |
| `fixture` | Stage B on `tests/fixtures/regress/` | `DEFINITE` of expected kind |
| `target` | Target harness (`inductor`, `tinygrad`, `mlx_jit`, `candle`) via triage, sanitize, or stage D | `CONFIRMED`/`DEFINITE` of expected kind |
| `ggml_audit`, `boundary`, `sentinel_variant`, `large`, `large_stride`, `diffexec` | Specialized audit/boundary/sentinel/large-stride/stage-D oracles | `CONFIRMED` attributed to bug |
| `none` | No detection path | Reason recorded; stays in denominator |

Only `detected` (`CONFIRMED`/`DEFINITE` and attributed) counts toward re-detection (`suspect`, `candidate` ,
`missed` , `skipped-*` , `error` do not). Controls count `fp` on any `CONFIRMED` /`DEFINITE`, `clean` when fully
analysed with 0 findings, else `not-analysed` . GPU exceptions promote to `CONFIRMED` only when text is
library-internal (e.g. `unable to load kernel` , `mtlcompiler` , `failed assertion` , or 3/3 `SIGSEGV`
/`SIGBUS`/`SIGABRT`, never `NotImplementedError` /`ValueError`/OOM/`not supported`), repeats 3/3 + fresh process,
and CPU succeeds. For element-wise ops with independent float64 references, a float64 arbiter isolates up to 8
GPU-only special-value failures for full 3/3 + fresh-process triage.

### Results

Snapshot: 2026-12-16, commit `797523e03dfc` , Lean deciding every `CONFIRMED` /`DEFINITE` tier; MLX 0.32.4 / 0.32.5
/ main `b38ebf4` , PyTorch 2.9.1 / 2.15.0 / nightly `2.17.0.dev20261209` , llama.cpp `b13115` (`98c7da3730c4`).

#### Summary

**Re-detection (not blind recall):** 30 of 42 bugs re-detected (`0.71`, Wilson 95% `0.56–0.83` ): Section A 7/8
(`0.88`, `0.53–0.98` ), Section B 23/34 (`0.68`, `0.51–0.81` ). 20/30 used tool-generated inputs; 10/30 used short
targeted programs.

| Class | Bugs (A + B) | Re-detected | Rate | Wilson 95% | Tool-generated input |
|---|---:|---:|---:|---|---:|
| Memory safety | 19 (2 + 17) | 15 | 0.79 | 0.57–0.91 | 7 |
| Race | 5 (1 + 4) | 4 | 0.80 | 0.38–0.96 | 2 |
| Numeric/semantic | 16 (5 + 11) | 11 | 0.69 | 0.44–0.86 | 11 |
| Missing kernel/abort | 2 (0 + 2) | 0 | 0.00 | 0.00–0.66 | 0 |
| **All** | **42 (8 + 34)** | **30** | **0.71** | **0.56–0.83** | **20** |

**Controls:** 30 cases, **0 `CONFIRMED` /`DEFINITE` findings**. 28 were `clean` (rule-of-three 95% upper bound
`3/28 = 10.7%` per control); 2 (`C-regress-torch-cumsum`, `C-regress-torch-index_add_aligned` ) ran only Apple MPS
kernels (`not-analysed`, exit `3` , excluded from bound).

**Stage A vs Stage B:** 6 of 14 sanitizer-path detections had zero Stage A findings (`N11` lint, `K1` , `B-mlx4772`
, `B-mlx4717` , `B-torch207900` , `B-torch207536` ), where Metal shader validation saw nothing. All 5 benchmarked
race bugs were self-found (4 detected: `mlx#4807` , `torch#207900` , `torch#208128` , `N11` ; `torch#203356` stayed
`SUSPECT` ).

**12 non-detections in the 2026-12-16 snapshot:** 8 had `path: none` (`N80`, `B-torch187089` , `B-torch175190` ,
`B-torch201745` , `B-tinygrad18701` , 3 candle bugs; later reduced to 3: `N80` unseeded, `B-torch187089`
rejection-listed, `B-torch175190` ), 2 were unpromoted harness candidates (`B-inductor-argtie`, `B-inductor-misc` ;
later routed through `verdictcheck` `observed` `harness` /`gpu-error` to `CONFIRMED` ), and 2 stayed `SUSPECT`
(`B-torch202600`, `B-torch203356` nondeterministic). 0 errors, 0 `missed` .

**Threats to validity:** self-selected bugs (16/18 fuzz re-detections replay discovery seeds); small class counts;
single run on one M4 Pro; controls are fixed twins rather than arbitrary workloads; 10/30 detections need targeted
programs; pinned nightly/main builds drift over time.

### Planted defects (random kernels)

64 seeds (`0..63`, M4 Pro / macOS 27.2), one defect planted per random UB-free kernel with a fixed twin. Cell
format: `detected at planted kind/line / other CONFIRMED-DEFINITE on mutants / any CONFIRMED-DEFINITE on twins` :

| Defect (bug / twin) | Mutants | Stage A | Stage B | Stage C | Stage D |
|---|---:|---|---|---|---|
| `oob-read`: `iu[gid + 1u]` / clamped | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `oob-write`: `ou` store shifted +1 / normal | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `race`: cross-SG TG exchange without/with barrier (`tpt >= 64`) | 47 | 6 / 0 / 0 | 47 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `uninit-read`: TG slot 0 unwritten / written | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `barrier-divergence`: barrier under `lid < tg/2` / unconditional | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `int-overflow`: `int * 3` (`nsw`) in index / `uint` | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `div-by-zero`: `/ (lid & 7u)` / `/ ((lid & 7u) \| 1u)` | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |

0 findings on all 431 twins and 0 wrong-kind/wrong-line findings on all 431 mutants. Stage C checks OOB, overflow,
and div-by-zero only; Stage D skips UB/unknown bytes by design.

### Held-out historical bugs

Blind recall on 55 upstream-fixed bugs in llama.cpp/ggml, MLX, and PyTorch MPS sampled from GitHub PRs prior to
running `airlean check` (parent vs fix commits/wheels, default settings; M4 Pro / macOS 27.2, 2026-12-13, commits
`ad1015fb3932` , `a1a72505aff2` , `2cbdb483bf5e` , `477944bbda10+dirty` , predating full Lean tiering):

| Bug group | Detected | Run | Wilson 95% |
|---|---:|---:|---|
| Invalid access or race (`OOB` 5/8, `INTOVF` 2/2, `DTYPE` 1/1, `MISALIGN` 1/1, `RACE` 1/2) | 10 | 14 | 0.45–0.88 |
| Other classes (`LAYOUT` 4/14, `LOGIC` 3/9, `MISSING` 0/5, `NAN` 0/3, `HOSTSYNC` 0/2, `LAUNCH` 0/2, 6 singletons 0/1 each) | 7 | 41 | 0.09–0.31 |
| **All** | **17** | **55** | **0.20–0.44** |

- **29 missed, 9 not analysed.** 19/29 misses were pure value bugs (no invalid access or race); remaining 10 were
  host-side errors (3), host sync (`SUSPECT` dispatch race, 2), compiler bug needing `--diffexec` (1), 32 KiB TG
  limit (`SUSPECT`, 1), Metal API-only misuse (1), colliding unrelated finding (`H-torch184328`, 1), and
  non-failing trigger (1). Of 9 not analysed, 5 failed on host, 2 ran only Apple MPS kernels, 1 timed out, 1
  errored. Median time to detect: 13 s (max 1,400 s).
- **False positives on fix controls: 1 of 52 analysed (`0.02`, Wilson 95% `0.00–0.10` ).** 43 had 0 findings; 8 had
  unrelated real bugs verified manually; 1 (`H-mlx4650`, MLX 0.32.4 reversed-index scatter) was a real FP caused by
  missing pre-offset `data_before` bytes, since fixed (bytes before binding offset are loaded from `data_before`
  and unrecorded bytes stay tainted; [bugs.md](bugs.md) section C).

### Validation

Proof hygiene and active regression commands:

```bash
python3 scripts/audit.py --forbidden lean                                                    # 0 forbidden tokens
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean # standard axioms only
cd lean && lake build airlean-test && lake exe airlean-test native-suite                     # 37/37 native suites
.venv/bin/python -m pytest -q -m "not gpu and not corpus and not slow"                       # fast E2E + contracts
```

#### Lean re-check of the known findings

Historical full re-check (2026-12-16, commit `797523e03dfc` , M4 Pro / macOS 27.2 `26B123` ) with Lean deciding
every `CONFIRMED` /`DEFINITE` tier (6-case fuzz subset):

| Source | Findings | Confirmed | `SUSPECT` by design | Refuted | Lost |
|---|---:|---:|---:|---:|---:|
| Golden cases (regression fixtures, kernel cases) | 28 | 27 | 1 | 0 | 0 |
| GPU gate | 36 | 35 | 1 | 0 | 0 |
| Benchmark cases (fuzz subset) | 6 | 6 | 0 | 0 | 0 |
| **Total** | **70** | **68** | **2** | **0** | **0** |

The 2 `SUSPECT` findings are one bug (`B-mlx4430` `oob-write` , intentionally capped as a fault after an OOB
store); its launch keeps its other `DEFINITE` findings, and all 30 controls stay clean.

Historical real-workload FP sweep: 14 workloads (12,927 launches on M4 Pro / macOS 27.2), 0 false positives, 1 real
`mlx#4772` on MLX 0.32.4.

### Reproducing the results

| Level | Scope | Command |
|---|---|---|
| Level 1 | GPU-free (`< 1 min`) | `.venv/bin/python -m pytest -q -m "not gpu and not corpus and not slow"` and `cd lean && lake exe airlean-test native-suite` |
| Level 2 | Standalone bug repros (no AIRLean required) | Run `<folder>/repro.py` or `run.sh` from [`qwopqwop200/AIRLean-bugs`](https://github.com/qwopqwop200/AIRLean-bugs) (`exit 1` reproduced, `0` not reproduced, `2` cannot run), or wrap with `airlean check -- ...` |
| Level 3 | GPU tests & full preflight | `scripts/preflight.sh` and `.venv/bin/python -m pytest -m gpu` |

Historical benchmark library versions: MLX `0.32.4` , `0.32.5` , main `b38ebf4` ; PyTorch `2.9.1` , `2.15.0` ,
nightly `2.17.0.dev20261209` ; tinygrad `0.14.0` ; llama.cpp `b13115` ; candle `0.11.1` .

### Kernel coverage

Static Stage B construct support is checked natively via `lake exe airlean-bin coveragecheck`
(`lean/AIRLean/Coverage/`).

Historical exercised-kernel census (`coverage-exercised.txt.gz`, 678 scan files, 2026-12-10; `At most analysed`
excludes `catalog-only` recordings without buffer snapshots: 465 MLX, 887 PyTorch, 74/182 MLX JIT):

| Library | Shipped kernels | Recorded | At most analysed | Value-checked |
|---|---|---|---|---|
| MLX 0.32.5 | 19,723; JIT slots 1,142 | 2,293 (11.6%); JIT 182/1,142 | 1,828 | not measured |
| PyTorch 2.15.0 MPS | 19,455 | 2,435 (12.5%) | 1,548 | not measured |
| llama.cpp b13115 | 1,504 | 240 (16.0%) | 240 | not measured |

Historical static support ledger (`stageb-support.json`, commit `6900fa6d` , 2026-12-17, M4 Pro / macOS 27.2,
toolchain `32023.922` ; static AIR construct support only, not runtime execution or bug-freedom; counts 1,643
compiled ggml kernels across 39 shader files vs 1,504 parsed from 41 `.metal` files above):

| Library | Shipped kernels | Statically blocked | Supported share | Blocking constructs |
|---|---:|---:|---:|---|
| MLX 0.32.5 | 19,723 | 0 | 100.00% | none |
| PyTorch 2.15.0 MPS | 19,455 | 0 | 100.00% | none |
| llama.cpp b13115 | 1,643 | 0 | 100.00% | none |

Runtime value-dependent stop histogram (`stageb-support.json`, fixed sampling, M4 Pro / macOS 27.2; `0` stops
applies to the non-Apple analysed subset only, and does not reflect `exact_input_share` , e.g. `0.079` on
`llama_s15m_q4_0` ):

| Workload | Library | Launches | Analysed | Apple skipped | Value-dependent stops |
|---|---|---:|---:|---:|---:|
| `mlx_tiny_lm_q4` | mlx 0.32.5 | 280 | 280 | 0 | 0 |
| `torch_tiny_lm_f16` | torch 2.15.0 | 163 | 75 | 88 | 0 |
| `torch_cnn` | torch 2.15.0 | 19 | 8 | 11 | 0 |
| `torch_conv_mpp` | torch 2.15.0 | 6 | 6 | 0 | 0 |
| `llama_s15m_q4_0` | llama.cpp b13115 | 215 | 215 | 0 | 0 |
