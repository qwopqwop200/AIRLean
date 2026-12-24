# Prove Mode, SpecBuilder, `ideal_real` Separation, and Canonical Assumptions

Self-contained reference for `airlean prove` specifications, naive-vs-tiled equivalence proofs, Python `SpecBuilder`, the `ideal_real` vs `bit-exact` tier separation, and all 21 canonical trust-base assumption IDs. See also [verdict-tiers.md](verdict-tiers.md) and [cli-and-schemas.md](cli-and-schemas.md).

## `airlean prove` Specification Language (`lean/AIRLean/Prove/Spec.lean`)

A `.spec` file declares the kernel launch geometry, buffer bindings, data properties, preconditions, and postconditions:

```text
kernel add_u32
grid 256
threadgroup 64
buffer 0 a u32[256]
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32
buffer 4 k u32 = 7
threadgroup_memory 0 256
const N = 256
property a range 0 1000
require n <= N
ensure for i in 0..N: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
```

- **Element types**: `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`, `f16`, `bf16`, `f32`.
- **Pre/post semantics**: In `require`, `b[i]` reads buffer contents before launch; in `ensure`, `b[i]` reads post-launch contents and `old(x)` reads pre-launch contents. Single-element buffers may be written `b` for `b[0]`. `for v in lo..hi:` quantifies over `lo <= v < hi`.
- **Buffer `property` declarations** (`BufProp`):
  - `property BUF injective` — all elements of `BUF` are pairwise distinct.
  - `property BUF range LO HI` — every element lies in `[LO, HI]`.
  - `property BUF injective_within_rows R D` — within each row of `R` elements, the first `D` elements (`1 <= D <= R`) are distinct.
  - `property BUF paged_digits S E P` — mixed-radix paged KV-cache layout (`S` slots/page, `E` element bytes, `P` page stride with `S * E <= P`).
- **Built-in reductions and operators** (`elabE`):
  - Reductions: `sum(k, lo, hi, body)` (int or float), `prod(k, lo, hi, body)` (int), `min_over(k, lo, hi, body)` (int, requires `lo < hi`), `max_over(k, lo, hi, body)` (int, requires `lo < hi`).
  - Integer/conditional ops: `min(x, y)`, `max(x, y)`, `select(c, x, y)`.
  - Float ops: `fma(x, y, z)`, `fabs(x)`, `fmin(x, y)`, `fmax(x, y)`, `fmin_nan(x, y)`, `fmax_nan(x, y)` (NaN-propagating min/max), `floor`, `ceil`, `trunc`, `rint`, `round`, `saturate`, `sqrt`.
  - Bit-level float/int inspection & reinterpretation: `bits(x)` (float to unsigned bit-pattern int), `signbit(x)` (boolean sign bit of a float), `bitcast(ty, x)` (width-preserving reinterpretation to target `STy`, e.g. `bitcast(u32, x)` or `bitcast(f32, u)`), plus type casts (`u32(x)`, `f32(x)`, etc.).

## Naive-vs-Tiled Equivalence (`--equiv` and `--uncompared`)

`airlean prove` proves **bit-exact** output equivalence between two kernels (e.g. a naive reference kernel and a shared-memory tiled implementation, even when their `tgAllocs` / threadgroup memory allocations and internal allocation IDs differ):

```bash
airlean prove naive.metal spec.spec --equiv tiled.metal --kernel2 gemm_tiled --uncompared scratch
```

- `--equiv FILE`: second `.metal` or `.ll` kernel to compare bit-for-bit against `SOURCE`.
- `--kernel2 NAME`: kernel name inside `--equiv` when it differs from the `kernel` directive in `SPEC`.
- `--uncompared BUF` (repeatable): exclude scratch or intermediate buffers from output equivalence comparison (listed in `prove-v1.json` under `uncompared`).
- On refutation, `counterexample.kind` is `"equiv-mismatch"` with `diff_buffers`, `inputs`, `outputs1`, and `outputs2`; pass `--gpu` to replay both kernels on the GPU and confirm.

## Python `SpecBuilder` (`airlean.checks.prove.SpecBuilder`)

Fluent Kani-style Python builder for `.spec` files:

- **`SpecBuilder.from_dispatch(dispatch, *, name_map=None, dtypes=None)`**: builds a `SpecBuilder` directly from a recorded `airlean.dispatch.Dispatch`, preserving grid/threadgroup dimensions, buffer slots and element counts, fixed `bytes_args` payloads, and `threadgroup_memory` sizes.
- **`SpecBuilder.from_reference(fn_source, inputs, *, kernel, grid, threadgroup, **kwargs)`**: captures a Python/NumPy/PyTorch reference function in an isolated subprocess (`airlean.checks.refcapture.capture_reference`), cross-checks the extracted symbolic spec on concrete random samples, and returns a populated `SpecBuilder`.
- Chain `.grid(...)`, `.threadgroup(...)`, `.buf(...)`, `.tgmem(...)`, `.const(...)`, `.property(...)`, `.require(...)`, `.ensure(...)`, then execute `.prove(source, ...)` or `.prove_equiv(source1, source2, kernel2=..., uncompared=...)`.

## `ideal_real` vs `bit-exact` Separation (`lean/AIRLean/Prove/IdealReal.lean`)

AIRLean enforces a strict type-level separation between bit-exact IEEE-754 equivalence and opt-in algebraic equivalence:

- `EquivTier.bitExact` (`"bit-exact"`): exact IEEE-754 / `BitVec` semantics (the default of `airlean prove --equiv`), faithfully modeling rounding, FMA single rounding, NaN payloads, signed zeros, FTZ, and overflow.
- `EquivTier.idealReal` (`"ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"`): strictly opt-in canonical multivariate rational polynomial normalizer (`RealPoly` / `idealRealEquivB_sound`) for proving algebraic identities such as reassociation, commutativity, distributivity, FMA decomposition, and split-K / tiled GEMM reduction equivalence over `Q`/`R`.
- Proved non-conflation theorems: `idealReal_never_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact` and `EquivTier.label_ne`. Never describe an `ideal_real` check as a bit-exact proof.

## Canonical Assumption IDs

Single source of truth: `AIRLean.Verdict.Assumptions.registry` in `lean/AIRLean/Verdict/Assumptions.lean` (24 IDs; mirrored in `airlean.report.lint_report.CANONICAL_ASSUMPTION_IDS`). Any report prose citing an `A-...` ID outside this table is flagged as `unknown-assumption-id` by `airlean.report.lint_report.check_report`.

| ID | Category | Summary |
|---|---|---|
| `A-MEM` | `memory-model` | Race-free Metal programs execute sequentially consistently on Apple Silicon hardware. |
| `A-SIMD` | `hardware` | Lanes of one SIMD group execute in lock-step with reconvergence at immediate post-dominators; branch arms execute sequentially in compiler-chosen order. |
| `A-CMD` | `runtime` | Metal orders GPU commands only through modelled Metal 3/4 fences, events, tracked resources, host synchronisation, serial encoders, and barriers. |
| `A-OBS` | `api` | Host code observes GPU completion only through completions, event values, and memory written by kernels. |
| `A-REPORT` | `api` | Metal reports command-buffer completion only once status reaches Completed, in queue order. |
| `A-RETAIN` | `api` | A retained command buffer keeps its referenced buffers alive, and purging may wait for in-flight GPU work. |
| `A-RES` | `api` | Every Metal residency call uses a selector matching the modelled residency words. |
| `A-ACCESS` | `api` | A kernel may read or write any buffer argument declared in its AIR that is not marked unused. |
| `A-OBE` | `hardware` | Threadgroups launch in index order, resident threadgroups stay scheduled while others spin, and at most C are resident concurrently. |
| `A-RLX` | `memory-model` | Metal `memory_order_relaxed` atomics provide per-location atomicity and modification order without happens-before. |
| `A-REPLAY` | `runtime` | Single-threadgroup witness replay assumes no earlier cross-threadgroup or later out-of-bounds store alters loads before the claimed fault. |
| `A-LLVM14` | `compiler` | Apple AIR integer, pointer, lifetime, and control-flow instructions follow LLVM 14 LangRef semantics. |
| `A-APPLE-FLOAT` | `numeric` | Apple Silicon GPU floating-point arithmetic follows IEEE 754 with measured Apple Silicon FTZ, rounding, and math-table rules. |
| `A-IEEE754` | `numeric` | Floating-point operations and special-value rules follow IEEE 754-2019. |
| `A-MEASURED` | `hardware` | Verdict rests on GPU probe behaviour measured on a validated Apple Silicon hardware/macOS profile. |
| `A-LAUNCH-LIMITS` | `hardware` | Launches exceeding device threads-per-threadgroup or 64 KiB threadgroup-memory limits are silently skipped or truncated as measured. |
| `A-GRID-WRAP` | `hardware` | Grid dimensions whose total thread count exceeds 2^32 wrap modulo 2^32 on Apple Silicon as measured. |
| `A-MERGED-LOAD` | `hardware` | Unaligned loads exhibit measured Apple Silicon merged-load behaviour. |
| `A-GPU-VALIDATION` | `runtime` | Apple Metal Shader Validation reports out-of-bounds, misaligned, or stack-overflow GPU faults faithfully. |
| `A-DETERMINISTIC-NO-ATOMICS` | `hardware` | A race-free, atomic-free Metal compute kernel produces identical output bytes across repeated runs with identical exact inputs. |
| `A-GPU-OBSERVATION` | `runtime` | Recorded GPU execution outputs and driver status codes faithfully reflect hardware execution of the replayed launch. |
| `A-HOST-CONTRACT` | `api` | Stage C `symbolic-sizes` findings depend on host launch-contract preconditions matching actual host runtime invariants. |
| `A-IDEAL-REAL` | `numeric` | Opt-in exact-real algebraic equivalence (`Prove.IdealReal`) ignores IEEE-754 rounding, NaN payloads, and overflow (never promoted to bit-exact). |
| `A-PROVE-DISJOINT-BUFS` | `memory-model` | Prove-mode proofs without explicit `alias` declarations assume distinct `[[buffer(n)]]` parameters do not overlap in backing memory. |
| `A-OPAQUE-POINTWISE` | `numerics` | Opaque/uninterpreted external or transcendental calls in prove mode are treated as deterministic pure functions of their bit-level operands. |
