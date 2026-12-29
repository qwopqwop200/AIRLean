# Apple GPU behaviour and empirical benchmark

Measured Apple Silicon GPU behaviour beyond the Metal Shading Language (MSL) specification, the Lean 4 semantics
(`lean/AIRLean/Sem/`, `Sem/ApproxRules.lean`) built on those measurements, cross-generation chip differences (M1, M2, M4
Pro, M5 Pro, M6), and the historical benchmark and kernel coverage ledger.

The 22 canonical trust assumptions (`A-MEM`, `A-SIMD`, `A-CMD`, `A-MEASURED`, etc.) are registered in
[Assumptions.lean](../lean/AIRLean/Verdict/Assumptions.lean). Per-chip profiles live in `lean/profiles/*.json` and are
synced into `Verdict/HwProfiles.lean` by `scripts/sync_hw_profiles.py`. Full 9/9 profiles cover Apple M4 Pro (`Apple9`)
and M6 (`Apple11`) on macOS 27.2 (`26B123`), and M5 Pro (`Apple10`) on macOS 27.3 (`26C62`, `26C91`). Partial 7/9
profiles (with `AIRLMT02` tables and live `diffexec`) cover M1 (`Apple7`) and M2 (`Apple8`) on macOS 26.7 (`25G342`)
and 27.2.1 (`26B131`).

Evidence tags are `MEASURED` (hardware probes originally on M4 Pro / macOS 27.2, Metal toolchain `32023.922`, extended
to M1-M6. Active validation uses `airlean doctor --probes`, `airlean-test native-suite`, and `tests/test_airlean.py`),
`MEASURED (one-off)`, `DOCUMENTED` (MSL 4.1 / Feature Set Tables / WWDC), `REVERSE-ENGINEERED` (Mesa `src/asahi`,
`applegpu`, `metal-benchmarks`, published papers), and `UNKNOWN`. AIRLean never drops UB solely because it is silent
on M4 Pro (except measured intra-SIMD lock-step, A-OBE spin-waits, and `strict_memflags` off). On unprofiled or partial
hardware, `verdictcheck` `hwGate` caps unverified measured rules at `SUSPECT` ([analyses.md](analyses.md),
[compat.md](compat.md)). Any address, branch, or divisor depending on an `APPROX` value caps at `SUSPECT`.

## Execution and memory model

### Execution: SIMD width, lock-step, forward progress, and barriers

| Area | Measured / documented behaviour | Tag & evidence | Lean model |
|---|---|---|---|
| SIMD width & partial groups | Width is 32 (`threadExecutionWidth = 32`). Under `dispatchThreads`, edge TGs report actual dims in `threads_per_threadgroup` and `simdgroups_per_threadgroup` (`dispatch_*` keep requested size). Linear index `x + y * actual_width` packs into SIMD-groups. `simd_sum(1)` / `simd_ballot` see only live lanes. | `MEASURED`, `DOCUMENTED` (`execution.partial_threadgroups`, `applegpu`) | `Sem/Concrete.lean` models all builtins |
| Intra-SIMD lock-step | 32-bit `r0l` exec-mask stack (`if_icmp`/`pop_exec`). Convergent store-then-load without `simdgroup_barrier` had 0 stale reads in `5.2e8` trials/variant on M4 Pro (nonzero on M1/M2). Cross-SG reads were mostly stale. Divergent odd/even arms run sequentially in compiler-chosen order. The read arm ran first in both orders, the collective arm runs first, and a simultaneous word store keeps lane 0. LLVM sinks `if (l == 0) buf[0] = 5; out[l] = buf[0]`. WarpDRF (`arXiv:2610.07541`) found 0 reconvergence mismatches on M1/M4. | `MEASURED`, `REVERSE-ENGINEERED` (`execution.lockstep*`, `applegpu`) | `Sem/RaceDet.lean`, `Sem/Finder.lean`, `SimdOrder.before_ordered`. Intra-SIMD conflicts are `SUSPECT` (noting convergent vs divergent). Collectives order participating lanes only |
| Forward progress | Intra-SIMD spin-wait and co-resident intra-TG SIMD-groups succeeded on M4 Pro (not spec-guaranteed before Apple11). Between TGs, waiting for the last TG timed out. In the Sorensen et al. (OOPSLA'21) litmus (32,768 TGs, `2^21` spin cap), waiting for an earlier TG never failed (393,216 waits, LOBE holds), nor did an adjacent later TG (589,824 waits). Waiting for TG `+16,384` failed 90-100%. A global spin lock (2..8,192 TGs) never starved. | `MEASURED`, `DOCUMENTED` (`execution.forward_progress`, `progress_litmus`, Feature Set Tables) | `Model/Progress.lean`. Earlier-TG releases are accepted (A-OBE). Later-TG spins report `SUSPECT` `occupancy-hang` |
| Barriers | Returned threads/SGs do not block `threadgroup_barrier` (MSL 6.10.1). On M4 Pro, barriers match by per-SG arrival count instead of call site (two sites in SG-uniform `if`/`else` pair), and divergent barriers do not hang. Mesa emits no instruction for SIMD-group barriers and load-waits + barrier for TG barriers. | `MEASURED`, `DOCUMENTED`, `REVERSE-ENGINEERED` (`execution.barriers`, Mesa `agx_compile.c`) | `Model/Barriers.lean`. `barrier-divergence` follows MSL 6.10.1. Early return before barrier is `SUSPECT` |

### Weak-memory litmus and synchronization

Cross-TG device-memory litmus tests with permuted locations under memory stress (`memory.message_passing`,
`memory.store_buffering`, `memory.tg_barrier_device`, 163,840 trials/row on M4 Pro) plus 100-run synchronization
patterns (`memory.sync_patterns`).

| Litmus / pattern | Weak or wrong outcomes (M4 Pro) | Spec / external evidence |
|---|---|---|
| MP: plain `volatile device` or `coherent(device)` data + flag | ~20% weak (`flag = 1, data = 0`) | MSL 4.8 requires `coherent(device)` + synchronization |
| MP: plain data + relaxed atomic flag | ~31% weak | MSL 6.16.1 says relaxed gives modification order only. GPUHarbor (ISSTA'23) observed MP/LB/SB/R/S/2+2W on 26 M1/M2 GPUs, 0 coherence violations |
| MP: relaxed flag + `threadgroup_barrier(mem_device)` both sides | ~2% weak | TG barrier does not synchronize between TGs |
| MP: relaxed flag + TG-scope `seq_cst` fence both sides | ~32% weak | Wrong scope (`thread_scope_threadgroup`) |
| MP: device-scope `seq_cst` fence reader-only / relaxed store + acquire load | ~7% weak each | One-sided sync does not synchronize |
| MP: relaxed atomics both data and flag / writer-only `seq_cst` fence / release store + relaxed load | 0 on M4 Pro (M6 saw 2/163,840 on relaxed-both) | Does not synchronize by spec |
| MP: device-scope `seq_cst` or release/acquire fences both sides, or Metal 4.1 `release`/`acquire` flag | 0 weak | Synchronizes (`DOCUMENTED`, Metal 4.1. Mesa lowers to cache flushes) |
| Store buffering (`SB`): relaxed atomics vs device `seq_cst` fences | ~0.6% weak vs 0 weak | Cross-TG reordering without fences |
| Same-TG device write (SG 0) -> read (SG 1) after `threadgroup_barrier` (`mem_none`/`mem_device`/`mem_threadgroup`) | 0 stale | `strict_memflags` off by default on M4 Pro. On -> `SUSPECT` |
| Decoupled look-back scan (512 TGs), split-K semaphore (256 TGs), last-block reduction (1,024 TGs) | 0/100 wrong with release/acquire or device fences. 100/100 wrong with relaxed atomics (or TG-scope fences) | Matches litmus rules |

AIRLean rules (`Sem/RaceDet.lean`, `Check/SyncRace.lean`) mark cross-TG plain-data + relaxed-flag races as `DEFINITE`
(`race-relaxed-flag` on spin-wait, `SUSPECT` when guarded by a schedule-dependent value like last-block `fetch_add`).
Vector clocks (Stage B) and `checkCutB` (witness replay) model device-scope release/acquire pairs and fences. One-sided
fences, TG-scope fences, and `threadgroup_barrier(mem_device)` do not synchronize.

### Out-of-bounds, uninitialised, misaligned access, textures, and access cost

| Domain | Measured / documented behaviour | Tag & evidence | AIRLean handling |
|---|---|---|---|
| Device OOB | Far OOB loads (`+64 B`..`+1 GiB`, `-16 KiB`, `-16 MiB`) return `0` and stores drop silently (AGX soft fault, no hardware bounds check). Small `MTLBuffer`s sub-allocate contiguously (64 x 256 B sit 256 B apart) and placement-heap neighbours alias even when unbound, so OOB reads/writes corrupt neighbours (`a[-1]` reads neighbour). Shader validation spaces buffers apart (it zeros loads and drops stores) and reports all these, except accesses before a binding offset inside the same `MTLBuffer`. | `MEASURED`, `DOCUMENTED`, `REVERSE-ENGINEERED` (`oob.no_validation`, `oob.shader_validation`, WWDC20 10616, `asahi_drm.h`) | Models whole `MTLBuffer`. Stage B OOB is `DEFINITE`, and exact-input Stage A shader validation emits separate `CONFIRMED` (`gpu-validation`) findings (`Verdict.triage` promotion is a standalone `verdictcheck` RPC op). Repros of visible corruption must run without validation. |
| Threadgroup OOB | On M4 Pro, 16-bit TG addresses wrap mod 64 KiB (`a[64..127]`, `a[16448]`, `a[65600]` alias `b[0..]`). Past total TG allocation, loads return `0` and stores drop (no cross-TG leak). Shader validation checks total TG allocation only and misses per-variable overrun. | `MEASURED`, `REVERSE-ENGINEERED` (`oob.no_validation`, Mesa `agx_nir_lower_shared_bitsize.c`) | Per-variable TG OOB is `DEFINITE` from Stage B (shader validation cannot see it). |
| Uninitialised memory | Uninitialised TG and thread-private stack arrays read `0` on M4 Pro / macOS 27.2 in 8,192 TGs and after marker dispatches (plausible link to M3+ Dynamic Caching, Apple tech talk 111375. M1/M2/other OS `UNKNOWN`). | `MEASURED`, `UNKNOWN` (`oob.no_validation`) | Kept as `DEFINITE` UB even though M4 Pro reads `0`. |
| Misaligned access | Plain loads/stores round addresses down to scalar alignment (`uint` `+1/+2 -> +0`, `float4` `+6 -> +4`, `ushort` odd -> even). 4-byte atomics round to 4 B. Validation reports none. Element-aligned vector loads are context-dependent. One `half4` at `+2` works, while 4 unrolled `half4` loads merge and round to 4 B (`+2 -> +0`, `+6 -> +4`). | `MEASURED`, `REVERSE-ENGINEERED` (`atomics`, `misaligned_merged_loads`, `applegpu`) | Sub-element misalignment is `DEFINITE`. Element-aligned vectors stay `SUSPECT` in the live pipeline (`Verdict/StageD.lean` `StageD.run` implements merged-load rounding confirmation via the standalone `verdictcheck` `stage_d` op). |
| Textures | MLX 0.32.4 and PyTorch embedded metallibs have no texture intrinsics (PyTorch uses MPS). OOB texture ops are defined since MSL 2.2 (writes ignored, reads return `0` with alpha `0`/`1`). In 36 formats (`R`/`RG`/`RGBA` x 8/16 unorm/snorm/uint/sint, 16f, 32u/s/f), unorm/snorm reads round `c / max` once. Writes map NaN -> 0, clamp, RNE. 8/16 int writes saturate. `f32 -> R16Float` rounds **toward zero** (overflow -> `65504`, `inf` kept, NaN -> `0x7e00`). | `MEASURED`, `DOCUMENTED` (MSL 2.2-4.1, exhaustive format checks) | `Sem/Texture.lean`, `Check/Texture.lean`. 2D buffer-backed textures have exact texels (writes taint backing bytes), others tainted. `sample`/`gather` are `APPROX`. OOB is `SUSPECT`. Intra-TG `race-texture` reaches `DEFINITE`. |

Memory access cost (`airlean perf`, `perf-access`. M4 Pro medians of 5 runs on a 64 MiB streaming fp32 load. Never
affects correctness findings).

| Lane stride (floats) | 1 | 2 | 3 | 4 | 8 | 16 | 17 | 32 | 33 | 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64-byte segments / SIMD access | 2 | 4 | 6 | 8 | 16 | 32 | 32 | 32 | 32 | 32 |
| Relative time vs stride 1 | 1.0 | 1.6 | 2.1 | 2.7 | 5.1 | 9.5-10.0 | 9.9-10.1 | 10.4-10.5 | 10.3-10.7 | 11.4-11.6 |

`perf-access` reports segments per SIMD access vs minimum (`ceil(bytes/64)`), uncached unique segments per barrier
epoch, and TG mod-32 word conflicts (strides 32 and 64 on 160 TGs x 1024 threads were slowest by a wide margin). It
leaves bank conflicts and occupancy to Xcode GPU Frame Capture.

### Graphics, texture filtering, and ray-tracing measurements (M4 Pro)

Live hardware measurements on Apple M4 Pro (`Apple9`, macOS 27.2 `26B123`, Metal `32023.922`, `MEASURED (one-off)`).
These measurements apply to M4 Pro only. Unprofiled chips stay capped at `SUSPECT`, and texture or ray-tracing value
semantics remain conservative `Lvl.apx` in Stage B.

| Subsystem | Measured M4 Pro behaviour (`26B123`, `32023.922`) | AIRLean handling |
|---|---|---|
| Fragment `discard_fragment()` & helper lanes | On a 4x4 render target discarding even `x` lanes (`x % 2 == 0`): `pre_atomics = 16`, `post_atomics = 8`, `leaked_discarded_writes = 0`, `active_writes = 8`, `surviving_dfdx_eq_1 = 8/8`, `surviving_dfdy_eq_1 = 8/8` (`dfdx = 1.0000`, `dfdy = 1.0000`). Discarded lanes demote cleanly to helper lanes without leaking `device` stores or atomics on M4 Pro. | MSL §6.12/§6.13 still makes post-discard derivatives UB across GPUs. `Sem/QuadUniform.lean` flags post-discard derivatives and implicit-LOD samples as `DEFINITE` (`quad-derivative-after-discard`) and divergent quad derivatives as `SUSPECT` (`quad-derivative-divergent`). |
| Texture `sample()` linear filtering & sRGB decode LUT | `R8Unorm` 2x1 linear sweep (256 points in `[0.25, 0.75]`): `linear_max_abs_err = 0.00196078` (`~1/510`, 8-bit sub-texel weight quantization, `256/256` distinct levels). `RGBA8Unorm_sRGB` 256-entry decode vs IEEE sRGB formula: `srgb_max_abs_err = 0.00012206` at byte `80` (GPU `0.08034188` vs IEEE `0.08021982`, `~2^-13` hardware LUT quantization). | `sample()`/`gather()` stay `Lvl.apx` (`SUSPECT`) on all chips. Intra-TG `race-texture` (including standalone `airlean kernel` ping-pong texture races) reaches `DEFINITE`. |
| Apple9 hardware ray-tracing core | 100 rays along a shared triangle diagonal `(0,0,5)-(1,1,5)`: `100/100` hits (`tri0 = 0`, `tri1 = 100`, watertight with zero edge cracks). Exact coplanar duplicate triangles at `z = 10` pick the deterministic lowest-ID winner (`tri2`). Angled ray intersection distance `t` vs FP64 Moller-Trumbore reference: `angled_t = 5.03115273` vs `ref_t = 5.03115304` (`abs_err = 3.18e-7`, `1` ULP in FP32). | Ray-tracing intersection outputs stay `Lvl.apx`. Spec-based BLAS/TLAS, scratch-buffer, and IFT slot-bound checks (`Hazard/RaytraceCheck.lean`) reach `DEFINITE` via `hazardcheck`. |

## Arithmetic, math ULP, and compiler quirks

GPU outputs are compared bit-for-bit against single-rounded binary64 references (with and without FTZ). Default `mathFloatingPointFunctions` is fast even under `-fmetal-math-mode=safe` (`air.fast_sqrt`/`fast_rsqrt`/`fast_exp`).
`-fno-fast-math` emits `air.sqrt`/`air.rsqrt` and unflagged `fdiv`. `air.compile.denorms_disable` is emitted under all
flags tested.

### Basic arithmetic, FMA, denormals, ties, NaN, and conversions

| Operation | fp32 safe (`-fno-fast-math`) | fp32 fast (default) | fp16 (both) | bf16 (both) |
|---|---|---|---|---|
| `+ - *` | CR, FTZ in/out | CR + FTZ | CR, denormals kept | CR via fp32, FTZ |
| `x / y` | CR + FTZ | up to 1.74 ulp (`a * rcp(b)`) | CR | CR via fp32 + FTZ |
| `1 / y` | CR | up to 1 ulp | CR | CR |
| `sqrt` | `precise::sqrt` (`air.sqrt`) CR | `fast::sqrt` up to 1.76 ulp | CR | via fp32 |

| Topic | Measured GPU behaviour (`MEASURED` on M4 Pro unless noted) | Lean rule (`Sem/Float.lean`, `Sem/ApproxRules.lean`) |
|---|---|---|
| FMA contraction | `a*b + c` emits `llvm.fmuladd` (fused unless `fp contract(off)`). Single-use `fmul fast` + `fadd fast` fuses (fp32/fp16/bf16). `a / b + c` lowers to `fma(a, rcp(b), c)`. | `fmuladd` fused. Contracted `fadd`/`fsub` of inexact `fmul`/`fdiv` is `APPROX` |
| Denormals & exact-value flush | On M1-M5 Pro (`fp32_ftz: true`, M6 `false`), fp32 arithmetic, compares (`x == 0` true), `sqrt`, `saturate`, `(half)x`, `dot`, `simdgroup_multiply_accumulate`, and `float -> bfloat` flush inputs/outputs. `fmin`/`fmax`/`abs`/`-x`/`copysign`/`clamp`/`select`/bit-copy and `half` denormals do not flush. `precise::fmod` keeps denormal `x` with normal `y` (denormal `y` -> NaN). Exact values `< 2^-126` flush **before rounding** on fp32 `*`, `/`, `fma`, `dot`, `simd_product`, fast `x * rcp(y)`, `matmul2d`, `ldexp`, and bf16 `fma`. | `Float.tinyFix` (`Sem/Float.lean`, `Sem/Tensor.lean`). Per-profile `fp32_ftz` |
| `fmin`/`fmax`/`clamp`/`fmedian3` | On all 81 `{+-1, +-d1, +-d2, +-0, NaN}` pairs, NaN loses. fp32 compares after FTZ and returns the winner unflushed. Ties return the **second** operand (`fmax(-0, +0) = +0`), except constants in slot 0 swap to slot 1. Nested `[0, 1]` lowers to `saturate` (NaN -> `+0`). `clamp(x, lo, hi)` matches `fmin(fmax(x, lo), hi)` except constant `x` wins ties with `hi`. `fmedian3` = `fmin_1(fmax_2(x,y), fmax_1(fmin_2(x,y), z))`. `simd`/`quad` min/max return lowest equal lane unflushed. | `Sem/FloatProofApple.lean`. Ties with folded constants, saturate lowering on NaN/0/denorm, and `fmedian3(NaN, NaN, z)` are `APPROX` in Stage B (commutative CSE bit-ties are marked approximate in Stage D `Sem/DiffExec.lean` and witness replay `Check/ReplayDefs.lean`) |
| NaN handling | Arithmetic canonicalizes to `0x7fc00000` (fp32), `0x7e00` (fp16), `0x7fc0` (bf16). `int(NaN) = uint(NaN) = 0`. `float <-> half` canonicalizes. `-x`/`abs`/`copysign` preserve payload (except standalone half `-h`/`abs(h)` -> `0x7e00` vs folded sign flip). Constant-folded NaNs keep payload even at `-O0`. Fast math folds `x/x -> 1` and `x-x -> 0`. | Canonicalizes arithmetic/conversions. Visible NaN bits (`bitcast`, `copysign` sign, int load) are `APPROX`, `isNaN` is exact |
| Conversions | `float -> half` RNE (`65520 -> inf`, see backend quirks). `float -> bf16` RNE + input FTZ. `float -> int/uint/char/short` saturating truncation (`NaN -> 0`). `i32/u32 -> f32/f16` RNE. `bf16 -> f32` preserves payload. Exception is `i64 -> f16`, which returns `+-inf` for `65504 < \|x\| < 65520` (`u64`/`i32 -> f16` return `65504`). | `i64 -> f16` returns GPU value + `APPROX`. Witness replay keeps `-> f16/bf16` unknown |
| SIMD reductions & prefix | `simd_sum`, `simd_product`, and `quad_sum` run ascending butterfly (`d = 1,2,4,8,16`, inactive lanes = identity). `simd_prefix_exclusive_{sum,product}` runs Sklansky inclusive scan shifted by 1 (lane 0 = identity, `-0.0` for sum). fp32 flushes passthrough lanes. | Bit-exact in `Sem/Combine.lean`, `Sem/Group.lean` |
| Integer ops, `dot`, `nextafter`, div0 | All MSL integer functions (`abs..clamp`, `mul24`/`mad24`, `extract/insert_bits`, `simd_{ballot,any,all,is_first}`) match bit-for-bit (`clamp` with `lo > hi` -> `hi`). `dot` = forward FMA chain (fp32 FTZ each step). `nextafter` steps bits without FTZ. `floor`/`ceil`/`trunc`/`rint`/`round`/`sign`/`step`/`fdim`/`fmod`/`ldexp`/`fma` are CR. Integer div0 does not trap. `int x / 0` -> `-1` (`x > 0`), `0` (`0`), `1` (`x < 0`). `uint x / 0` -> `0xFFFFFFFF` (`0` for `0`). `x % 0 -> x`. | Bit-exact. `div-by-zero` reported immediately at execution |

### Math ULP, hardware reciprocal, and measured tables

`MEASURED` (`fp.math_ulp`, `2^20` random inputs/fn, `fp.half_math_exhaustive`, `fp.rcp_model`).

| Function | Precise max ulp | Fast max ulp | MSL spec (precise) | Correctly rounded share |
|---|---:|---:|---:|---|
| `exp` / `exp2` / `exp10` | 1.40 / 1.44 / 1.40 | 63.3 / 1.44 / 74.8 (`x <= 88`) | 4 | fp32 `exp2` 63.8% (precise = fast) |
| `log` / `log2` / `log10` | 2.50 / 2.87 / 2.70 | 3.84 / 2.87 / 3.65 | 4 | fp32 `log2` 49.0% (precise = fast) |
| `sin` / `cos` (`\|x\| <= 100`) / `tan` | 2.62 / 2.61 / 3.94 | same / same / 4.99 | 4 / 4 / 6 | untabled (bounded by `Sem/SpecUlp.lean`) |
| `tanh` / `sinh` / `cosh` | 2.52 / 2.76 / 1.81 | 19,270 / 6,027 / 63 | 5 / 4 / 4 | untabled (`tanh` abs err `2e-7` near 0) |
| `asin` / `acos` / `atan` | 2.74 / 2.78 / 2.78 | 3.3 / 3.4 / 3.0 | 4 / 4 / 5 | untabled |
| `asinh` / `acosh` / `atanh` | 3.88 / 2.35 / 3.74 | `inf` / 12.6 / 793,563 | 4 / 4 / 5 | untabled |
| `sqrt` / `rsqrt` / `1/x` (fp32) | 0.5 / 0.5 / 0.5 (CR) | 1.76 / 0.65 / 1.0 | CR | precise 100% (float inputs), fast 70.0-71.7% / 95.7% / 89.6% |
| `pow` | 1.52 | 31.8 | 16 | untabled |
| half `rsqrt`, `sqrt`, `1/x`, `x/y` | 0.5 (CR) | 0.5 (CR) | 1 | 65,536 / 65,536 (`x/y` CR on all `2^32` pairs, one-off) |
| half `exp*`, `log*`, `sin`, `cos`, `tanh` | `<= 0.5` | `<= 0.5` | 1 | all but 1-7 of 65,536 |

Hardware reciprocal (`Sem/FastDiv.lean`, `out/cache/rcp/`). On M4 Pro, fp32 fast `1/x` depends only on the 23-bit
mantissa (`-1/0/+1` ulp offset scaled by `2^-e`, FTZ) and fast `x / y = fl(x * rcp(y))`. With `--rcp` on verified
`allows_measured_tags && fp32_ftz` profiles (`Cmd/AirCheck.lean`), computed-divisor index-path fast `fdiv` is exact
(subnormals are still unknown).

Measured math tables (`Sem/MathTab.lean`, passed via `--math FILE`) cover 21 half functions (`air.<f>.f16`, 65,536 entries
each), fp32 `fast::rsqrt` (two `2^23` even/odd-exponent tables), fp32 `fast::sqrt` (`fl(x * rsqrt(x))`), and fp32 `exp2`
(`F = floor(x * 2^23)`, `T[F mod 2^23] * 2^(F div 2^23)`), plus `fast::exp`/`fast::exp10` via `exp2(fl(x * c))`
(`0x3FB8AA3B` / `0x40549A78`). To avoid fast-math rewrites (`exp(a)*exp(b)`, `sqrt(x)*sqrt(x)`, `b/sqrt(a)`),
`MathTab.lean` marks a tabled call exact only when its operand is computed (not folded or another math call) and no use
is a division, fast product, math call, phi, or private store. Untabled fp32 ops (`log2`, precise
`exp`/`log`/`sin`/`cos`/`tan`/`tanh`/`pow`) are `APPROX`, bounded by `Sem/SpecUlp.lean` intervals.

### Measured Metal backend anomalies and airsmith rules

Every backend deviation found by probes and historical `airsmith` differential fuzzing (`-O0`/`-Os`/runtime,
`-ffast-math` on exact multiples of `0.25`, EMI mutations) is encoded in `lean/AIRLean/Sem/ApproxRules.lean`.

| Anomaly / backend quirk | Measured GPU behaviour (M4 Pro, toolchain `32023.922`) | Lean rule (`Sem/ApproxRules.lean`) |
|---|---|---|
| 1. Uniform `float -> bfloat` (`anomalies.bf16_uniform_conversion`) | `fptrunc float %x to bfloat` on a uniform value sometimes compiles to float-to-**half** (`1.0 -> 0x3c00` vs `0x3f80`) in Metal 3.1-4.0 depending on surrounding code. | Unpredictable at AIR (`A-BACK`). Stage D catches it via `format-signature`. |
| 2. `udiv`/`urem` of constant near `2^32` (`anomalies.udiv_constant_dividend`, seeds 30, 837, 200502) | 32-bit `C / d` or `C % d` (and 64-bit with 32-bit `ulong(d)`) for literal/folded `C in [2^32 - 128, 2^32)` gives wrong answers for `d < 362` (`0xFFFFFFFF / 3 = 3579139454`). Loaded `C`, `C <= 2^32 - 129`, signed, and 16-bit are exact. | Exact quotient marked `APPROX` unless dividend is an argument or runtime load. |
| 3. `popcount` of selected all-ones (`anomalies.popcount_all_ones`, seed 1272) | `popcount(c ? 0xFFFFFFFFu : 0u)` returns `16` (signed `-1` gives `16`, `~0ul` gives `32`). Non-all-ones are exact. | `APPROX` on computed all-ones (non-constant/load/arg). |
| 4. `madsat` with known-zero multiplicand (seeds 200027, 200215) | 16/32-bit `madsat(a, b, c)` returns `0` instead of `c` when backend knows `a` or `b` is `0` (literal, folded, `mul24(0u, x)`, range-known). 8/64-bit and loaded zeros are exact. | `APPROX` on 16/32-bit `mad_sat` with non-load/non-arg zero multiplicand. |
| Half constant division `x / c` (seed 300117) | Lowered to `x * half(1 / c)` in fp32 and rounded once (not CR unless `1 / c` exact. Loaded `c` and fp32 are CR). | `APPROX` when `c` folds from constants with inexact reciprocal. |
| Narrow-operand fp32 `sqrt`, `rsqrt`, `1.0f / x` (seeds 1516, 100480) | Converted `half`/`bfloat` operands (through `fneg`/`fabs`/vector/phi/`rint`/`floor`/`ceil`/`trunc`/`round`) are 1 ulp off (`x/y`, `2.0f/x`, `-1.0f/x`, `precise::divide` are CR). | Propagates narrow tag through ops/phis -> `APPROX`. |
| `half(min/max/clamp/select)` with inexact float constant (seeds 1259, 103980, 104156) | Winning constant rounds toward zero (`2051 -> 2050`, `-65501 -> -65472`, `70000 -> 65504`, `1e-7 -> 2^-24`) in safe and fast math. Loaded `c`, multi-use float `min`, and bf16 are RNE. | `APPROX` for folded/function constants, `-O0` allocas, uninlined calls, phis, selects, and converted integer selects. |
| Folded `1`/`-1`/`0` & `APPROX` loop exits (seeds 3200, 202058, 878) | Folded unit/zero constants leave denormal `x` unflushed. Folded denormal constants skip FTZ. Loop exit on `APPROX` taints region-defined registers. | `APPROX` on denormal operand/unflushed result and tainted branch regions. |

### `simdgroup_matrix` and Metal 4.1 packed formats (FP8, FP4, UE8M0, MX `matmul2d`)

`air.simdgroup_matrix_8x8_{load,store}(ptr, extent, stride, origin)` addresses `(row, col)` at
`ptr + (col + origin.0) * stride.0 + (row + origin.1) * stride.1` in signed 64-bit arithmetic and **ignores `extent`**
(stores write all 64 elements). `simdgroup_multiply_accumulate` runs an ascending forward FMA chain (`k = 0..7`,
fp32/half/bf16, FTZ each step on fp32/bf16. Modelled in `Sem/Combine.lean` `mma8`/`mmaAll` and `Sem/GroupEval.lean`. Witness replay requires
`--math` for value-dependent MAC claims).

Metal 4.1 packed numerics (`MEASURED` on M4 Pro, `packed.numerics` / `packed.mx_matmul2d`, `Sem/PackedFloat.lean`,
`Sem/Tensor.lean`).

| Format / op | Measured behaviour and Lean rule |
|---|---|
| FP8 E4M3FN (`metal_fp8_e4m3_format`) | All 256 `unpack<float>` match OCP E4M3FN (`0x7f`/`0xff` -> `0x7fc00000`, `-0.0` kept). `pack` RNE+saturate round-trips 254 finites, saturates `+-Inf`/overflow to `+-448.0` (`0x7e`/`0xfe`), NaN -> `0x7f`. |
| FP8 E5M2 (`metal_fp8_e5m2_format`) | All 256 `unpack<float>` match OCP E5M2 (`0x7c`/`0xfc` = `+-Inf`, `0x7d..0x7f`/`0xfd..0xff` -> `0x7fc00000`). `pack` maps NaN -> `0x7e`, `saturation_mode::none` -> `0x7c`/`0xfc`, `saturate` -> `+-57344.0` (`0x7b`/`0xfb`). |
| FP4 E2M1 (`metal_fp4_e2m1_format`) | All 16 nibbles match OCP E2M1 (low = even lane, high = odd lane). `pack` saturates `+-Inf`/overflow to `+-6.0` (`0x7`/`0xf`), NaN -> `+0.0` (`0x0`). |
| UE8M0 scales & MX `matmul2d` (`tensor_blockwise<..., 32, 1>`) | `e in 1..254` scales by `2^(e - 127)` bit-exactly. `e = 0` (`2^-127`) flushes to `0.0` under FTZ. `e = 255` (`0xff`) yields `+Inf` on nonzero dot products and `qNaN` on zero dot products (`fp8UE8M0ToF32` returns `qNaN` for `255`). Multi-block `K = 64` MX `matmul2d` is deterministic. FP4 `e2m1 x e2m1 -> f32` is `0` ULP vs exact `f64 -> f32`, while FP8 (`e4m3`, `e5m2`, `half x e4m3`) differs by `21..2144` ULP (`_v2`/`_v3` scaled/packed ops are `APPROX`). |

### Interpreter model map

| Modelled semantics | Lean modules (`lean/AIRLean/`) | Verification |
|---|---|---|
| Float ties, FTZ, `Float.tinyFix`, NaN canonicalization, `ApproxRules` | `Sem/{Float,FloatProofApple,ApproxRules,Concrete}.lean` | `airlean-test native-suite`, `floatcheck` |
| SIMD butterfly reductions, Sklansky prefix, `simdgroup_matrix` MAC | `Sem/{Combine,Group}.lean` | `airlean-test native-suite`, `grouptest` |
| Index-path `--rcp`, math tables, ULP intervals, packed FP8/FP4/UE8M0 | `Sem/{FastDiv,MathTab,SpecUlp,PackedFloat}.lean` | `airlean-test native-suite` |
| Release/acquire sync, intra-SIMD rules, TG/uninit messages, textures | `Sem/{RaceDet,Finder,RulesDefs,Texture}.lean`, `Check/{SyncRace,Texture}.lean` | `airlean-test native-suite`, `tests/test_airlean.py` |
| Launch limits, grid wrap, occupancy-hang, emulated int64 atomics, Metal 4 tensor ops | `Verdict/Guards.lean`, `Hazard/TraceExtract.lean`, `Model/Progress.lean`, `Check/Replay.lean`, `Sem/{Tensor,TensorProof}.lean` | `airlean-test native-suite`, `tests/test_airlean.py` |

Unmodelled items are per-SG barrier arrival counting, exact fast `fdiv` off index paths, `arcp`, untabled fp32
`fast::rsqrt`, commutative `fmin`/`fmax` CSE, and `fmedian3(NaN, NaN, z)`.

## Atomics, limits, and Metal 4 tensor ops

### Atomics and device launch limits

| Fact | Measured / documented behaviour | Tag & AIRLean handling |
|---|---|---|
| `atomic_float` | Device `fetch_add`/`fetch_sub` use fp32 RNE + FTZ (nondeterministic order). CAS compares raw IEEE bit patterns (`+0.0 != -0.0`, NaN bitwise). `threadgroup atomic_float` does not compile. | `MEASURED`, `DOCUMENTED`. Stage A skips nondet on kernels with atomics. Lean models fp32+FTZ and flags float-CAS loops with `fcmp` as `DEFINITE` `float-cas-compare`. |
| 64-bit atomics | `atomic_ulong` `min`/`max` work on M2/M4 Pro/M5 Pro/M6 (unsupported on M1). `fetch_add` does not compile. AGX has no float atomic opcode. PyTorch `c10/metal/atomic.h` emulates narrow types via 32-bit CAS and int64 add as two 32-bit adds with carry (not 64-bit atomic). | `MEASURED`, `REVERSE-ENGINEERED` (`atomics64`, Mesa `agx_opcodes.py`). Two-word int64 atomic adds report `SUSPECT` `atomic64-emulation`. |
| M4 Pro device limits | `maxThreadsPerThreadgroup = 1024`, `maxThreadgroupMemoryLength = 32,768`, `maxBufferLength = 28.08 GiB` (`30,150,672,384` B), `recommendedMaxWorkingSetSize` ~37.4 GiB (48 GB unified), Apple1-9, Metal 4. | `MEASURED`, `DOCUMENTED` (`limits`). |
| Grid wrap, `tpt`, TG cliff | Grid x-axis `>= 2^32` wraps silently mod `2^32` (2D grids `> 2^32` total with axes `< 2^32` run fully). `tpt > maxTotalThreadsPerThreadgroup` or `> 1024` skips dispatch silently (`Completed`). Dynamic TG memory works up to 48 KiB (M1/M2) or 64 KiB (M4 Pro/M5 Pro/M6). Above ceiling, M4 Pro silently corrupts 16,384 words/TG, M5 Pro skips, and M6 panics `AGXk`. | `MEASURED` (`limits`, `hazards.limits`). `grid-axis-wrap` is `DEFINITE` `launch-limit`, and `tpt > limit` (`launch-threads`) is `DEFINITE` (reaching `CONFIRMED` on sentinel skip via standalone `hazardcheck` `confirm`). TG `> 32 KiB` is `SUSPECT` up to `tg_limit` (`64 KiB` default in `Pipeline.lean`, configurable per profile in `HazardRules.lean`) and `DEFINITE` above. |
| GPU errors & unbound buffers | Wild device loads/stores finish `Completed` even under validation (only GPU timeout reliably sets `MTLCommandBufferStatusError`). Unbound `[[buffer(k)]]` passes `0x0` in a fresh CB, but in a second encoder of the **same** CB leaks the previous encoder's pointer/bytes unless cleared by `setBuffer:nil` (`MTL_DEBUG_LAYER=1` flags both). | `MEASURED` (`hazards.gpu_error`, `oob.unbound_buffer`). Unbound indices never emit `DEFINITE` null access. `setBuffer:nil` models null. |

### Dispatch ordering (Metal 3, blits, ICBs, Metal 4)

Measured on M4 Pro (50 runs/row, `hazards.ordering*`, `I` = ICB command, `D` = dispatch, `I|I` = two
`executeCommandsInBuffer` calls).

| Scope / relation | Tracked (stale/50) | Untracked (stale/50) | `HazardRules.lean` tier |
|---|---:|---:|---|
| Metal 3: one concurrent compute encoder, no barrier | 50/50 | 50/50 | `DEFINITE` / `CONFIRMED` |
| Metal 3: concurrent encoder + `memoryBarrierWithScope:` or `memoryBarrierWithResources:` | 0/50 | 0/50 | Ordered (partial barrier -> `SUSPECT`) |
| Metal 3: serial compute encoder, two encoders of one CB (with/without fence), or two concurrent encoders | 0/50 | 0/50 | Ordered (`cross-encoder` -> `SUSPECT`) |
| Metal 3: two CBs on one queue, no sync (vs `encodeSignalEvent`/`encodeWaitForEvent`) | 0/50 (0/50) | 50/50 (0/50) | Untracked `DEFINITE`. Passes sharing any writable tracked buffer order as a whole (`const`-only does not) |
| Metal 3: two queues, no sync | 1/50 | 50/50 | Untracked `DEFINITE`, tracked `SUSPECT` |
| Blit 2nd vs dispatch: two CBs one queue / two queues | 0/50 / 1-5/50 | 50/50 / 50/50 | Untracked `DEFINITE`. Tracked: same-queue ordered, cross-queue `SUSPECT` |
| Blit 1st vs dispatch: two CBs one queue / two queues | 0/50 / 50/50 | 0/50 / 47-50/50 | Untracked: same-queue `SUSPECT`, cross-queue `DEFINITE`. Tracked: same-queue ordered, cross-queue `SUSPECT` |
| ICB `II` (one execute call, no `setBarrier` vs with `setBarrier`) | 50/50 (0/50) | 50/50 (0/50) | `DEFINITE` in both serial (`icb-call`) and concurrent (`concurrent-encoder`) encoders |
| ICB `I\|I`, `ID`, `IDI`, `IID` (concurrent vs serial encoder) | 49-50/50 vs 0/50 | 49-50/50 vs 0/50 | Concurrent `DEFINITE`, serial ordered (`DI`/`DID`/`DII` 0/50 -> `SUSPECT`) |
| Metal 4 (no auto hazard tracking): one encoder, two encoders in one CB, two CBs one queue, or two queues (no sync) | 49-50/50 (RAW/WAR/WAW) | 49-50/50 | `DEFINITE` / `CONFIRMED` (`cross-encoder-mtl4`, cross-CB, cross-queue. WAR/WAW-only is preview `dispatch-race-war-waw`) |
| Metal 4: `barrierAfterEncoderStages:`, `q_barrier` (`vis = None/Device`), fence, or `signalEvent`/`waitForEvent` | 0/50 | 0/50 | Ordered (`vis = 0`, partial fences, mixed Metal 3/4 -> `SUSPECT`) |

GPU-encoded ICBs (`MTLIndirectComputeCommand` lacks getters) are still "cannot check".

### Metal 4 `matmul2d`, `convolution2d`, and `cooperative_tensor`

`MEASURED` (`tensor` probe, implemented in `Sem/Tensor.lean`, proved in `Sem/TensorProof.lean`).
`MetalPerformancePrimitives` lowers to external symbols
`__tensorops_impl_matmul2d_op_run_cooperative_<L>_<R>_<D>[_v2|_v3]` (`_v3` = Xcode 27.3 ABI, 20-byte descriptor,
dynamic `k = -1` or `2^31 - 1`, `_v2`/`_v3` add scale type, block sizes, and static extents),
`__tensorops_impl_convolution2d_op_run[_cooperative]_...` (76-byte NHWC/HWIO descriptor), descriptor intrinsics
(`air.init_strided_private_tensor.*`, `get_extent`, `slice`, `get_data_pointer`, innermost-first, `Tensor.ofCode` /
`Tensor.ofMpp`), and cooperative helpers (`init`, `num_elements`, `data_size`, `is_valid_element`, `get_coordinate`,
`get_element_pointer`, `load_dv_*`, `store_dv_*`).

On Apple9 (M4 Pro), each 8x8 tile assigns lane `l` horizontal pair `(row, col)` and `(row, col+1)` (`qid = l/4`,
`row = (qid & 4) + (l/2) % 4`, `col = (qid & 2)*2 + (l % 2)*2`), which matches `simdgroup_matrix` and tiles over a
shape-dependent SIMD-group grid `(gr, gc)`. The 13-triple `exactTypes` set for `matmul2d` (`f32xf32->f32`, `f16xf16->f32/f16`,
`bf16xbf16->f32/bf16`, all 6 mixed `f32`/`f16`/`bf16->f32`, and `i8xi8`/`u8xu8->i32`, with `relaxed_precision` identical)
and the 9-triple `convExact` set for `convolution2d` (the 5 homogeneous float triples plus `i8xi8`/`u8xi8`/`u8xu8`/`i8xu8->i32`)
are bit-exact. It runs sequential fp32 FMA with FTZ and `0x7fc00000` NaN. Out-of-extent reads return `0` without
accessing memory. Mismatched SIMD-group count reports `launch-limit` (`tensor-op-scope`), and non-uniform entry reports
`barrier-divergence` (`tensor-op-uniform`). `convolution2d` tiles 8-position `pw x ph` (`pw = max 2^k <= min(W, 8)`) x
8 channels round-robin to SGs (padding taps read weights so `0 * inf = NaN`. Ragged destinations like `5x3`/`7x7`/`14x14`
write past bounds as `SUSPECT` Apple-code `oob-write`).

In framework usage, MLX 0.32.4 dispatches `*_nax` on Apple10+. PyTorch 2.15 uses MPP tensor ops on M4 (SDPA prefill,
`grouped_mm`, `_int_mm`, `scaled_mm`, `conv1d`/`conv3d`, linalg). `Sem/Tensor.lean` models descriptors in thread memory
(`DEFINITE` OOB/races. `tensor-op` graduated from `--preview`. Stage D caps tensor-op mismatches). Non-cooperative
`matmul2d`, `_v2`/`_v3` FP8/FP4/UE8M0 scales, unmeasured grids/types, unverified NAX layouts, and mismatched `K` are
`APPROX`. Multi-SG cooperative inputs, legacy `cooperative_destination_tensor_*`, and non-rank-2 `matmul2d` (including
rank-1 dynamic-`k`) stop as unsupported.

### NAX (Apple10/Apple11) 16x16 layout probe and promotion checklist

On Neural Accelerator GPUs (`Apple10` M5 Pro, `Apple11` M6, `tensor_nax: true`), low-precision
`matmul2d`/`convolution2d` use 16x16 NAX tiles (`fragNax` uses `q = lane >> 2`, `fr = (q & 4) + ((lane >> 1) % 4)`,
`fc = (q & 2) * 4 + (lane & 1) * 4`, `dr in {0, 8}`, `dc in {0..3}`, `simdgroup_matrix_mapping_fraction = 0.25`), while
any `f32`-input path (`f32xf32`, `f32xf16`, `f16xf32`, `f32xbf16`, `bf16xf32 -> f32`) keeps Apple9's 8x8 layout (`1.0`).

On Apple M5 Pro (`Apple10`, macOS 27.3 `26C91`), NAX layouts measured 100% bit-exact on 27/27 `cooperative_tensor`
shapes/grids (including idle SGs `2,3,6,7` on `64x32` over 8 SGs), 13/13 `matmul2d` dtype triples, 10/10 cooperative
inputs (`op = 0, 1`), 6/6 Metal 4.1 FP8/FP4 (`fp8e4m3`, `fp8e5m2`, `fp4e2m1 -> f32`), 10/10 `convolution2d` shapes
(`pw = 2^log2(min W 16)`, `ph = 16/pw`, `dr in {0, 8}`, 16-channel tiles), and 9/9 `convolution2d` dtype triples.
`Sem/Tensor.lean` implements `layoutNax` and `convLayoutNax` (2D NAX coordinate injectivity is proved via `fragNax_injective`
and `coopCoordNax_injective` in `Sem/TensorProof.lean`), verified live via `diffexec` (44/44 cases, 0 mismatches). Both M5 Pro profiles enable `nax_coop_tensor_layout_verified` and
`nax_conv2d_layout_verified`. M6 (`apple-m6-macos-27.2-26b123.json`) keeps both `false` until measured
(`LayoutMode.unmeasuredNax` -> `APPROX`).

> Archived v1.x measurement. `eval/research/probes/tensor.py` was retired in v2.0.0. The M5 Pro
> NAX numbers below record the historical probe output used to populate `lean/profiles/` and
> `lean/AIRLean/Sem/Tensor.lean`.

To promote new Apple10/Apple11 hardware in v2.x, follow these steps.

1. Run `airlean doctor --probes` and `airlean selftest` on the target chip, and verify any new
   NAX `cooperative_tensor` / `convolution2d` mappings with an external Metal probe before enabling
   them.
2. Encode verified 16x16 fragment (`fragNax` / `layoutNax`), SIMD-group grid (`gridsNax`), and `convolution2d` (`convLayoutNax`) mappings in
   `lean/AIRLean/Sem/Tensor.lean` gated by NAX-verified profile flags so unverified shapes/chips are `APPROX`.
3. Run `airlean-test native-suite`, `tests/test_airlean.py`, and live GPU checks on target hardware with 0 mismatches
   and 0 false positives.
4. Set `nax_coop_tensor_layout_verified` / `nax_conv2d_layout_verified` to `true` only in measured
   `lean/profiles/<slug>.json` files (never when `tensor_nax` is `false`), then run
   `.venv/bin/python scripts/sync_hw_profiles.py`.
5. Run `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean && cd ..`,
   `python3 scripts/audit.py --forbidden lean`, `.venv/bin/python scripts/sync_hw_profiles.py --check`, and pytest.

## Cross-generation Apple Silicon matrix and driver ledger

### Apple Silicon matrix (M1, M2, M4 Pro, M5 Pro, M6)

Probes, live GPU canaries, and exhaustive $2^{32}$ fp32 / $2^{16}$ fp16 math-table checks ran on AWS EC2 `mac2.metal`
(M1) and `mac2-m2.metal` (M2) on macOS 26.7.3 (`25G342`) and 27.2.1 (`26B131`), M4 Pro on 27.2 (`26B123`), M5 Pro on
27.3 (`26C62`, `26C91`), and M6 on 27.2 (`26B123`).

| Behaviour | M1 / M2 (`Apple7`/`8`) 26.7 & 27.2 | M4 Pro (`Apple9`) 27.2 | M5 Pro (`Apple10`) 27.3 | M6 (`Apple11`) 27.2 | AIRLean rule |
|---|---|---|---|---|---|
| FP32/BF16 subnormals (`denorms_disable`) | FP32 **FTZ**. Software BF16 has no input FTZ (NaN -> `0x7fff`/`0xffff`) | FP32 & BF16 **FTZ** (NaN -> `0x7fc0`) | FP32 & BF16 **FTZ** | **NO FTZ** (`fp32_ftz: false`), gradual underflow everywhere | Recorded as `fp32_ftz` in `HwProfiles.lean` and parameterized in `MathTab.lean` / `Check/Machine.lean` (`Pipeline.lean` currently derives `ftz` from `air.compile.denorms_disable`). `float -> bf16` subnormal/NaN `APPROX` |
| Fast SFU ULP bounds | `fast_{log*,sin,cos,tan}` up to 14.48M ULP / `inf` | Tight | Matches M4 Pro | Matches M4 Pro | `SpecUlp.lean` returns `none` on f32 `fast_{log*,sin*,cos*,tan*,*h}`. `fast_{exp*,pow*}` and all `precise` keep sound bounds |
| Dynamic TG memory cliff | **48 KiB** (`65536 B` had 4/512 mismatches) | **64 KiB** (0 mismatches) | **64 KiB** (`> 64 KiB` skipped) | **64 KiB** (`> 64 KiB` panics `AGXk` at `agxk_usc_priv_mem_pool_sma.cpp:826`) | Per-profile `tgMemoryWorks` (`HwProfiles.lean`, `Guards.lean`, `HazardRules.lean`) |
| Math tables (`2^32` / `2^16`) | Negative `exp2` differs on 60,991,094/$2^{32}$ (`exp2(-1) = 0x3efffffe`). Half/rsqrt/sqrt 0/$2^{32}$ (`AIRLMT02` `163c4d59...`) | 0/$2^{32}$ FTZ (`AIRLMT01` `cf56e876...`) | 0/$2^{32}$ FTZ (`AIRLMT01` `cf56e876...`) | 0/$2^{32}$ non-FTZ (`AIRLMT03` `7eceb344...`, same LUT bytes + subnormal `clz`) | `MathTab.lean` supports `AIRLMT01` (FTZ), `AIRLMT02` (no `exp2`), `AIRLMT03` (non-FTZ) |
| Metal 4 `matmul2d` / `cooperative_tensor` | Unavailable 26.7. In 27.2, 8x8 (`1.0`), 13/13 `exactTypes` bit-exact | 8x8 (`1.0`), 13/13 bit-exact | **NAX** verified. 16x16 (`0.25`) low-prec, 8x8 `f32`-input, 44/44 live `diffexec`. 5 half/bf16 value combos non-bit-exact | **NAX** unverified. 16x16 (`0.25`), 5 half/bf16 combos non-bit-exact | `Tensor.lean` checks `Port.nax` (`exactTypesFor`/`convExactFor`, `layoutNax`/`convLayoutNax`, `_v3`, fail-closed `APPROX`) |
| Convergent intra-SIMD TG (`ls_tg`/`ls_tg_plain`) | 10,331/3,064 (M1), 2,102/3,364 (M2) stale | 0 stale | 0 stale | 0 stale | Same-SIMD races are `SUSPECT` |
| Uniform `float -> bf16` anomaly | Not reproduced (software BF16) | Reproduced | Reproduced | Reproduced | `format-signature` verified on M4 Pro/M5 Pro/M6, capped on M1/M2 |
| MP (`plain+relaxed` / `relaxed`) | 0/163,840 weak (SB 126 M1 / 143 M2) | 51,335/163,840 (SB 903, relaxed 0) | 48/163,840 (SB 1,104, relaxed 0, `corr` 4,853) | 116,486/163,840 (SB 0, relaxed 2, `corr` 4,734) | `race-relaxed-flag` verified on M4 Pro/M5 Pro/M6, capped on M1/M2 |
| 64-bit `ulong` atomic min/max | M1 unsupported, M2 supported | Supported | Supported | Supported | Documented here (not a field in `lean/profiles/*.json` or `HwProfiles.lean`) |
| Shader validation log format | `Invalid <space> <op> at offset N, executing kernel function` (26.7) / framed (27.2) | `Invalid <op> in '<space>' address space ... executing compute function`, `====`-framed | Same as M4 Pro | Same as M4 Pro | Both parsed in `Verdict/StageA.lean` and `Native/Pipeline.lean` |

Open items are Apple M3 (`Apple9`) profile (`airlean doctor --probes`, [compat.md](compat.md)), hardware algorithms for
fp32 `log2`/`sin`/`cos`, unmeasured tensor grids and `convolution2d` OOB writes, exact trigger of uniform
`float -> bf16`, stronger `corr` probe, and half `fneg`/`fabs` folding and commutative `fmin`/`fmax` CSE conditions.

### Mesa KosmicKrisp driver and compiler bug ledger

Compute-relevant Mesa KosmicKrisp workarounds audited on Apple M4 Pro / macOS 27.2 (`26B123`), toolchain `32023.922`.

| Workaround | Bug class | M4 Pro / macOS 27.2 | AIRLean rule / impact |
|---|---|---|---|
| `KK_WORKAROUND_18` | Stale device read after barrier/fence in MP (macOS 26.x, fixed in 27) | Not reproduced (5,120/5,120 fresh) | Device release/acquire fence ordering holds |
| `KK_WORKAROUND_19` | TG register spill reading 0 under indirect dispatch (`FB25516856`, M1/M2) | Not reproduced (0/512 on M4 Pro, M1, M2) | No change |
| `KK_WORKAROUND_15` | `device volatile coherent(device)` load miscompile (macOS 27.0 beta) | Not reproduced (0/64, `--diffexec` clean) | No change |
| `KK_WORKAROUND_14` | Folding `NaN * 0.0` or `0.0 < abs(NaN)` under `MTLMathModeRelaxed` (without `nnan`) | **Reproduced** (`0.0f < abs(NaN) -> 1` relaxed. `NaN * 0.0` kept. Safe returns `0`) | `Sem/ApproxRules.lean` and `Sem/DiffExec.lean` mark relaxed/fast `fcmp` on NaN as `APPROX`. Safe is exact |
| `KK_WORKAROUND_9` | Loop sole-`break` reconvergence (`if (simd_is_first()) { ballot = simd_ballot(true); break; }` -> `0xFFFFFFFF`) | **Reproduced** (all 32 lanes see `0xFFFFFFFF`) | Post-dominator reconvergence agrees bit-for-bit (256/256 bytes). No change |

## Re-detection benchmark and kernel coverage

> Archived v1.x empirical benchmark tables. The historical Python benchmark, fuzzer, and harness
> runners (`airlean/dev/`, `airlean/targets/`, `airlean/fuzz/`, `eval/`) were retired before
> v2.0.0. Tables below preserve those M4 Pro (20 GPU cores, 48 GB, macOS 27.2 `26B123`, Python
> 3.12.7) snapshots. Active verification runs via `lake exe airlean-test native-suite` (16 compiled
> suites) and `tests/test_airlean.py`.

Retired v1.x baseline snapshots (format 1, previously read by v1.x `airlean selftest`) pinned the 55-case GPU gate (25
bugs, 30 controls) and 4-workload inference ledger (tiny Llama in MLX and PyTorch MPS, PyTorch CNN, llama.cpp
`stories15M q4_0`). They matched launches on `kernel`, `status`, `inputs_exact`, `not_analysed`, `findings`,
`definite_found`, `tier`, `kind`, and `known` while ignoring `time_limited` and `nondeterministic`.

### Re-detection (42 of the original 49 bugs) and controls (0/28 FP)

Snapshot `2026-12-16` (commit `797523e03dfc`, Lean deciding every strong tier, MLX `0.32.4`/`0.32.5`/`b38ebf4`, PyTorch
`2.9.1`/`2.15.0`/`2.17.0.dev20261209`, tinygrad `0.14.0`, llama.cpp `b13115`, candle `0.11.1`). Covers 42 of the
original 49 [bugs.md](bugs.md) rows before `K2` (8/8 Section A, 34/41 Section B. Excluded are `B-mlx5060`, `B-mlxlm2010`, `B-mlxlm2172`,
`B-torch200736`, `B-torch200789`, `B-ggml32621`, `B-tinygrad-assign`) on `fuzz`, `san`, `fixture`, `target`,
`ggml_audit`, `boundary`, `sentinel_variant`, `large`, `large_stride`, `diffexec`, and `none` paths. Only attributed
`CONFIRMED`/`DEFINITE` counts as detected (internal GPU crashes/signals require 3/3 + fresh repro + CPU pass).

| Class | Bugs (A + B) | Re-detected | Rate | Wilson 95% | Tool-generated input |
|---|---:|---:|---:|---|---:|
| Memory safety | 19 (2 + 17) | 15 | 0.79 | 0.57-0.91 | 7 |
| Race | 5 (1 + 4) | 4 | 0.80 | 0.38-0.96 | 2 |
| Numeric/semantic | 16 (5 + 11) | 11 | 0.69 | 0.44-0.86 | 11 |
| Missing kernel/abort | 2 (0 + 2) | 0 | 0.00 | 0.00-0.66 | 0 |
| **All** (Section A 7/8 = 0.88, B 23/34 = 0.68) | **42 (8 + 34)** | **30** | **0.71** | **0.56-0.83** | **20** |

Controls cover 30 cases with **0 `CONFIRMED`/`DEFINITE` findings** (28 `clean`, rule-of-three 95% upper bound `3/28 = 10.7%`.
2 MPS-only controls `C-regress-torch-cumsum` and `C-regress-torch-index_add_aligned` were `not-analysed` exit `3`). Six of
14 sanitizer-path detections (`N11`, `K1`, `B-mlx4772`, `B-mlx4717`, `B-torch207900`, `B-torch207536`) had zero Stage A
validation hits. 4/5 race bugs were detected (`mlx#4807`, `torch#207900`, `torch#208128`, `N11`. `torch#203356` stayed
`SUSPECT`). Of 12 snapshot non-detections, 8 had `path: none` (later reduced to 3, `N80`, `B-torch187089`,
`B-torch175190`), 2 were later promoted via `verdictcheck` `observed` (`B-inductor-argtie`, `B-inductor-misc`), and 2
stayed `SUSPECT` (`B-torch202600`, `B-torch203356`), with 0 errors and 0 `missed`. Threats to validity are self-selected
bugs (16/18 fuzz hits replay discovery seeds), small class counts, single M4 Pro host, fixed-twin controls, 10/30
targeted programs, and nightly drift.

### Planted defects (64 seeds) and held-out bugs (55 upstream)

Planted defects use 64 random UB-free kernels (`seeds 0..63`, M4 Pro) with one defect and a fixed twin per seed (format
is `detected at kind/line / other strong on mutants / any strong on twins`. 0/431 findings on twins and 0 wrong-kind/line
on mutants).

| Defect (bug / twin) | Mutants | Stage A | Stage B | Stage C | Stage D |
|---|---:|---|---|---|---|
| `oob-read`: `iu[gid + 1u]` / clamped | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `oob-write`: `ou` store shifted `+1` / normal | 64 | 64 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `race`: cross-SG TG exchange without/with barrier (`tpt >= 64`) | 47 | 6 / 0 / 0 | 47 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `uninit-read`: TG slot 0 unwritten / written | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `barrier-divergence`: barrier under `lid < tg/2` / unconditional | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| `int-overflow`: `int * 3` (`nsw`) in index / `uint` | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |
| `div-by-zero`: `/ (lid & 7u)` / `/ ((lid & 7u) \| 1u)` | 64 | 0 / 0 / 0 | 64 / 0 / 0 | 64 / 0 / 0 | 0 / 0 / 0 |

Held-out blind recall on 55 upstream-fixed bugs in llama.cpp/ggml, MLX, and PyTorch MPS sampled from GitHub PRs before
running default `airlean check` (`2026-12-13`, median detect time 13 s, max 1,400 s. 29 missed including 19 pure value
bugs, 9 not analyzed).

| Bug group | Detected | Run | Wilson 95% | Fix-control FP note |
|---|---:|---:|---|---|
| Invalid access or race (`OOB` 5/8, `INTOVF` 2/2, `DTYPE` 1/1, `MISALIGN` 1/1, `RACE` 1/2) | 10 | 14 | 0.45-0.88 | 1 FP in 52 analysed controls (`0.02`, 95% `0.00-0.10`). It was `H-mlx4650` (missing `data_before` bytes), since fixed ([bugs.md](bugs.md) Section C) |
| Other classes (`LAYOUT` 4/14, `LOGIC` 3/9, `MISSING` 0/5, `NAN` 0/3, `HOSTSYNC` 0/2, `LAUNCH` 0/2, 6 singletons 0/1) | 7 | 41 | 0.09-0.31 | 43 controls clean. 8 had manually verified unrelated real bugs |
| **All** | **17** | **55** | **0.20-0.44** | - |

### Lean re-check, kernel coverage, and reproduction

Historical full Lean re-check (`2026-12-16`, `797523e03dfc`, M4 Pro, 30/30 controls clean, both `SUSPECT`-by-design
items are `B-mlx4430` `oob-write` after an OOB store). A separate 14-workload sweep (12,927 launches on M4 Pro) found 0
false positives and 1 real `mlx#4772` on MLX 0.32.4.

| Source | Findings | Confirmed | `SUSPECT` by design | Refuted | Lost |
|---|---:|---:|---:|---:|---:|
| Golden cases (regression fixtures, kernel cases) | 28 | 27 | 1 | 0 | 0 |
| GPU gate | 36 | 35 | 1 | 0 | 0 |
| Benchmark cases (fuzz subset) | 6 | 6 | 0 | 0 | 0 |
| **Total** | **70** | **68** | **2** | **0** | **0** |

Static Stage B construct support is audited natively via `lake exe airlean-bin coveragecheck`
(`lean/AIRLean/Coverage/`). Historical exercised census (`2026-12-10`, 678 scan files) and static support ledger
(`2026-12-17`, `6900fa6d`, M4 Pro).

| Library | Shipped kernels | Recorded | Analysed (excl. catalog-only) | Statically blocked | Supported |
|---|---:|---:|---:|---:|---:|
| MLX 0.32.5 | 19,723 (+1,142 JIT) | 2,293 (+182 JIT) | 1,828 (465 catalog-only) | 0 | 100.00% |
| PyTorch 2.15.0 MPS | 19,455 | 2,435 | 1,548 (887 catalog-only) | 0 | 100.00% |
| llama.cpp b13115 | 1,504 parsed / 1,643 compiled | 240 | 240 | 0 | 100.00% |

Runtime value-dependent stop histogram (`stageb-support.json`, fixed sampling on M4 Pro. `0` stops applies to the
non-Apple analysed subset, independent of `exact_input_share`, e.g. `0.079` on `llama_s15m_q4_0`).

| Workload | Library | Launches | Analysed | Apple skipped | Value-dependent stops |
|---|---|---:|---:|---:|---:|
| `mlx_tiny_lm_q4` | mlx 0.32.5 | 280 | 280 | 0 | 0 |
| `torch_tiny_lm_f16` | torch 2.15.0 | 163 | 75 | 88 | 0 |
| `torch_cnn` | torch 2.15.0 | 19 | 8 | 11 | 0 |
| `torch_conv_mpp` | torch 2.15.0 | 6 | 6 | 0 | 0 |
| `llama_s15m_q4_0` | llama.cpp b13115 | 215 | 215 | 0 | 0 |

| Level | Scope | Command |
|---|---|---|
| 1 | GPU-free (`< 1 min`) | `.venv/bin/python -m pytest -q -m "not gpu and not corpus and not slow"` and `cd lean && lake exe airlean-test native-suite` |
| 2 | Standalone bug repros (no AIRLean) | `<folder>/repro.py` or `run.sh` in [`qwopqwop200/AIRLean-bugs`](https://github.com/qwopqwop200/AIRLean-bugs) (`exit 1` reproduced, `0` clean, `2` cannot run), or `airlean check -- ...` |
| 3 | Full preflight, axioms, and GPU tests | `scripts/preflight.sh`, `python3 scripts/audit.py --forbidden lean`, `cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean`, and `.venv/bin/python -m pytest -m gpu` |
