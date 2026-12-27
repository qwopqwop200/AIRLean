# Static and formal analyses

Beyond concrete GPU replay (stage A) and stage B's Lean AIR evaluator, AIRLean provides solver-backed symbolic
execution (`--symbolic`, stage C), specification proving (`airlean prove`), static 32-bit address-overflow auditing
(`airlean-bin overflowcheck`), Wave 1–9 compiled Lean static and relational analyses (`airlean-bin wavecheck`), and
the Lean-enforced tiering and false-positive rules (`airlean-bin verdictcheck`).

## Symbolic execution (stage C)

Stage B runs recorded launches concretely, sampling launches with more than 64 threadgroups under
`--threadgroups auto` and stopping at time caps ([usage.md](usage.md#time-controls)). Stage C executes a kernel
symbolically over thread and threadgroup indices across the full grid in one run, and supports symbolic host
parameters under a host contract (size mode). A symbolic hit becomes `DEFINITE` only after stage B reproduces it on
the witness threadgroup and Lean proves the fault holds for every value of the unknown data ([Queries for
Lean](#queries-for-lean)). Everything else stays `SUSPECT` .

**Implementation and requirements.** Stage C runs natively in compiled Lean 4 via
`lake exe airlean-bin leaneval --symb` and `lake exe airlean-bin symbcheck` (`lean/AIRLean/Symb/`: `Term.lean` ,
`Enum.lean` , `SVal.lean` , `Engine.lean` , `Intr.lean` , `Exec.lean` , `Search.lean` , `Sizes.lean` ,
`TabSound.lean` , `SymEvalProof.lean` ; orchestrated by `lean/AIRLean/Native/Pipeline.lean` ). No z3 is used.
Requirements: current `airlean-bin` and CaDiCaL (bundled in the macOS arm64 wheel, `AIRLEAN_CADICAL` ,
`elan which cadical` , or `PATH` ). Missing tools exit `4` (API raises `ToolError` ).

### Use and verdicts

`--symbolic` is supported on `airlean analyze` , `airlean check` , and `airlean stream` (not `airlean kernel` ) and
runs on every launch where stage B did not run all threadgroups (`run < total`).

```bash
airlean check --symbolic my_script.py
airlean analyze run.jsonl --symbolic --report report.md
lake exe airlean-bin leaneval --symb LAUNCH_DIR
lake exe airlean-bin symbcheck QUERY.q
```

In size mode (`Symb/Sizes.lean`), host parameters (`setBytes` fields, `threads_per_threadgroup` , `grid` ,
`buffer_length` , `tgmem` ) are 64-bit bit-vectors constrained by a host precondition `pre` .

| Verdict | Meaning |
|---|---|
| `violation-confirmed` | At least one `DEFINITE` finding: a concrete witness (threadgroup, thread, and in size mode a concrete launch) where stage B reports `DEFINITE` of the same kind and IR line, and Lean's `checkAir` query holds |
| `safe-for-this-launch` | Every path explored, every check proved unsatisfiable, and no construct skipped (in size mode, for all parameter values satisfying `pre`) |
| `incomplete` | Budget, path limit, wall cap, loop unroll bound, solver `unknown`, unsupported construct, or unconfirmed symbolic hits; never claims safety |

### Properties and model

Stage C checks the same finding kinds as stage B so confirmation matches on `(kind, line)` :
- `oob-read` / `oob-write` : loads, stores, atomics, `memset` /`memcpy`, and `simdgroup_matrix` loads/stores across
  device buffers (whole `MTLBuffer` ), `setBytes` , globals, threadgroup memory, and thread allocas.
- `int-overflow` : poison from `nsw` /`nuw`/`exact` (including `i1` ), shift `>=` bit width, out-of-range `fptosi`
  /`fptoui`, `llvm.abs(INT_MIN)` (scalar or vector lane), or `llvm.ctlz` /`cttz(0, true)` reaching an address,
  branch/switch condition, divisor, or `memset` /`memcpy`/`memmove` length (reported at the poison-producing line;
  data-only poison is not reported).
- `div-by-zero` : zero divisor or `INT_MIN / -1` .
- `undef-use` : executing `unreachable` .

| Component | Model |
|---|---|
| Thread builtins | `thread_position_in_threadgroup` and `threadgroup_position_in_grid` are bounded bit-vectors; partial `dispatchThreads` edge groups use `min(T, G - tg*T)`. Derived builtins are expressions over them; scalar args stay concrete |
| Values | Exact IR-width QF_BV integers with unsigned intervals that settle most bounds checks without SAT. Floats evaluate concretely when all inputs are concrete and exact on the GPU; approximate ops (`exp`, `sin`, `pow`, fast-math `sqrt`/`fdiv`, contracted `fadd`, operand-dependent NaN/FTZ/signed-zero cases) become unknown, and comparisons on unknown floats become fresh Booleans |
| Memory | Loads read recorded bytes when the snapshot is valid, no writable view of the `MTLBuffer` exists, and the address is concrete or has `<= 64` aligned candidates (`ite`). Aligned symbolic reads of a valid read-only buffer return a fresh value bounded by buffer min/max; other loads and all threadgroup loads return fresh data-dependent values. Thread allocas are exact per path |
| Control flow | Path-sensitive DFS with phi nodes and inlined calls; branches split only when both sides are satisfiable. Non-loop-exit symbolic branches (and data-dependent branches at loop exits) merge at the immediate post-dominator via `ite` guards when the region has no loop, defined-function call, memory intrinsic, atomic, barrier, new alloca, or multi-allocation select |
| Loops | Unrolled while the exit condition is concrete. Past `unroll` (`>= 64`), `trySummarizeAffineLoop` (`Symb/Exec.lean`) summarizes canonical counted affine loops in one pass; unsummarizable loops follow the exit and mark `incomplete` (`"loop unroll bound reached"`) |
| Intrinsics (`Symb/Intr.lean`) | Symbolic integer min/max/clamp/abs/`mul_hi`/`max3`/`min3`/`median3`/`abs_diff`/`any`/`all`, saturating and halving ops, overflow intrinsics, bit-manipulation (`rotate`, `popcount`/`clz`/`ctz`/`reverse_bits`/`extract_bits`/`insert_bits`, `fshl`/`fshr`, `bswap`), `mul24`/`mad24`, conversions, and memory intrinsics. Barriers are no-ops; SIMD/quad collectives and `simdgroup_matrix` multiplies return fresh data-dependent values (`simdgroup_matrix` load/store check each lane's two elements). `sincos`/`frexp` check pointer writes of unknown values. Unknown pointer-taking intrinsics end the path (`incomplete`) |
| Solver (`Symb/Enum.lean`, `Symb/Solve.lean`) | Queries first run exact row enumeration (up to `ENUM_LIMIT` rows*nodes and `ROWS_CAP` bytes). Remainder go to `optProg` (`simpProg`, `Prove.prune`, `withDivFacts`, `simpProg`), short-circuiting if constant `1` (`Prog.holds_of_opt_imm`), else bit-blasting for CaDiCaL (50,000 conflict cap; 100,000 in size mode). UNSAT requires Lean's verified LRAT checker; models are evaluated against the query. `Symb/Narrow.lean` narrows zero-extended ops and power-of-two divisions; `Symb/DivFact.lean` adds proved quotient and ceil-division bounds (`addFact_sound`, `addCeilFact_sound`, `addCeilMulFact_sound`) |
| Budget | Counted in deterministic CPU-work units (`WORK_PER_S = 10^9`, `STEP_WORK` per instruction), independent of host load; wall clock only enforces a `WALL_CAP = 4x` safety cap (`incomplete`). Per-check term numbering starts at `0` |

### Confirmation, evaluation, and pipeline integration

For each satisfiable `(kind, line)` , stage B's finder (`leaneval` in-process) runs the witness threadgroup alone.
Only when that run reports `DEFINITE` for the same kind and line does Lean check the fault query. Up to 3 models
per path (max 4 paths) are tried; unconfirmed candidates stay `SUSPECT` . Confirmed findings carry
`details["source"] = "symb"` , `witness_tg` , `witness_lid` , `symb_condition` , `in_concrete_sample` ,
`symb_verdict` , and `symbcheck` .

In size mode, the model builds a concrete launch (patched `setBytes` , grid, threadgroup size, resized buffers
filled by repeating recorded bytes up to 1 MiB / 64 MiB / 1 GiB caps; `REPLAY_LIMIT = 1 GiB` ). Witnesses whose
path depends on buffer data are never `DEFINITE` in size mode. Size mode splits on up to 256 feasible threadgroup
sizes (keeping `tg * T + lid` linear) and narrows 64-bit host parameters from bounds proved under `pre`
(`contractBounds` in `Symb/Sizes.lean` ).

Historical evaluation against shipped `mlx.metallib` vs MLX HEAD (all-threads mode on recorded launches): FFT
`#4740` , strided scan `#4430` (witnesses outside concrete sample), conv1d `#4750` , conv2d `#4653` (witness
outside concrete sample), and `layer_norm` `#4772` all gave `violation-confirmed` on shipped AIR and `safe` on HEAD
(except `#4430` , where HEAD changed buffer signature). In size mode, `resample_u32` /`resample_i32`
(`tests/kernels/symb_overflow.metal`) and shipped MLX `layer_norm` (`1 <= n <= 6656`, 26 threadgroup sizes) gave
`violation-confirmed` , while `resample_u64` and HEAD `layer_norm` proved `safe` .

In `lean/AIRLean/Native/Pipeline.lean` , `--symbolic` runs per distinct launch signature (including linked/visible
functions and dylibs) after stage B succeeds with `run < total` , using stage A's reconstructed inputs. Pipeline
`--symbolic` emits only `DEFINITE` findings, merged with stage B on `(kind, kernel, line)` .

### Queries for Lean

Stage C verifies each reproduced candidate via `checkAir` (one query, plus a consistency check on `invalid` ) or
the `checkFault` fallback (`faultQuery` in `Symb/Search.lean` , checking validity of the implication and
satisfiability of witness hypotheses):

| Path / outcome | Verdict | Meaning |
|---|---|---|
| `checkAir` (`details.symbcheck_path = "air"`) `valid` | `DEFINITE` | Lean runs the witness thread with its own evaluator over symbolic unknown bytes; `AIRLean.Symb.SymEval.concrete_sound_of_check_opt` / `concrete_sound_of_opt_imm` proves the thread faults for every value of them (`oob-read`, `oob-write`, `div-by-zero`, `int-overflow`) |
| `checkFault` (`to_query`, `Tab.query`) `valid` | `SUSPECT` | Used when `SymEval.formula` does not support the kernel/kind (e.g. `undef-use`); `Symb/TabSound.lean` proves `Tab.query`, `SVal`, `AMem.cut`, and `undef-use`, while full `Symb/Exec.lean` exploration is not end-to-end proved against AIR |
| `invalid` or `unknown` | `SUSPECT` | Fault depends on unknown data or solver hit conflict limit |
| Unsatisfied model | Error (exit `4`) | Tool bug |

`AIRLEAN_SYMB_DUMP=DIR` writes each `Engine.query` to `DIR/*.q` for standalone checking with
`lake exe airlean-bin symbcheck` .

**Limitations:** single-launch only (cross-threadgroup races and barrier divergence belong to stage B); barriers
are no-ops and memory written by other threads reads unknown; non-concrete floats stay unknown; accesses assume IR
`align` and ignore inbounds-GEP poison; large kernels (sorting networks, quantized GEMMs) may hit the 30 s budget
(120 s size mode) and end `incomplete` ; texture writes, Metal 4 tensor ops, and indirect calls end the path
(`incomplete`).

---

## Prove mode: `airlean prove`

`airlean prove KERNEL.metal SPEC` verifies whether a kernel satisfies an output specification for **every** input
buffer state and **every** thread schedule under Lean's AIR semantics (`lean/AIRLean/Sem/`, [lean.md](lean.md) ).
`.metal` files compile with fast math (`mathMode` 2), matching `airlean kernel` ; `.ll` files are read directly.

```text
$ airlean prove docs/examples/add.metal docs/examples/add.spec
PROVED: add (examples/add.metal, docs/examples/add.spec)
  certificate: checked, not saved (--cert DIR)
  times (ms): check 740, samples 20, sat 2309, symbolic 5
```

| Answer | Exit | Meaning |
|---|---|---|
| `PROVED` | `0` | `requires -> obligations /\ ensures` holds for all inputs: either simplified directly to true (`mode: "trivial"`) or CaDiCaL proved its negation UNSAT and Lean's LRAT checker accepted the proof. Unsatisfiable `require` clauses still exit `0` with `WARNING:` and `vacuous` in JSON |
| `REFUTED` | `1` | Concrete inputs satisfying `require` where Lean semantics faults or violates an `ensure` (full buffers in `--json`; replayed on GPU with `--gpu` giving `gpu: confirmed` on match). Unsupported kernels still run concrete samples and can be refuted |
| `UNKNOWN` | `3` | Unsupported construct, possible race, barrier mismatch, timeout, or unconfirmed solver model |
| `PARTIAL` | `3` | `--only PATTERN` checked a subset of slices; unchecked slices remain, so `PROVED` is never claimed |

Exit `2` = usage/spec/compile error. Exit `4` = missing/stale `proveCheck` (`lean/Cmd/ProveCheck.lean`), missing
CaDiCaL, or malformed decider output.

| Option | Meaning |
|---|---|
| `--timeout S`, `--conflicts N` | CaDiCaL time cap in seconds (default `60`) and per-goal conflict cap (`-c N`) |
| `--only PATTERN` | Check only matching obligation/`ensure` slices (repeatable; exits `3` `PARTIAL`; incompatible with `--cert`/`--check-cert`) |
| `--max-unroll K` | Per-branch symbolic loop unroll bound (default `32`) |
| `--samples N`, `--seed SEED` | Concrete random pre-check runs (default `16`, seed `1`) |
| `-D NAME[=VAL]`, `--fc INDEX=TYPE:VALUE` | Preprocessor macros and `[[function_constant(INDEX)]]` bindings (repeatable) |
| `--jobs N`, `--slice` / `--no-slice`, `--no-cache` | Parallel per-goal CaDiCaL slicing (default `min(4, cpus)` when multi-goal unless `--cert` without `--slice`) and local untrusted LRAT cache under `out/cache/prove_lrat/` (hits always re-run Lean's `LRAT.check`) |
| `--equiv KERNEL2.metal`, `--equiv-tier {bit-exact,ideal-real}`, `--kernel2 NAME`, `--uncompared NAME` | Prove byte-for-byte device-memory equivalence between two kernels (`Prove.proveEquiv_sound` / `proveEquiv_sound_sliced`) |
| `--cert DIR`, `--check-cert DIR` | Write or verify SHA-256-bound `manifest.json` plus `formula.cnf`/`proof.lrat` (or `slices/<i>.{cnf,lrat}`); `--check-cert` checks source, AIR, spec, `-D`, `--fc`, compile options, checksums, and `--equiv` hashes, then re-derives formulas and runs Lean's LRAT checker |
| `--gpu`, `--json [FILE]`, `--debug` | Replay `REFUTED` counterexample on GPU; emit JSON; print error tracebacks |

### Spec language

One statement per line, `#` comments (full example: [docs/examples/add.metal](examples/add.metal) ,
[docs/examples/add.spec](examples/add.spec) ):

```text
kernel add_u32
grid 256
threadgroup 64
buffer 0 a u32[256]            # arbitrary contents
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32                 # scalar: `n` reads n[0]
buffer 4 k u32 = 7             # fixed contents
threadgroup_memory 0 256
const N = 256
require n <= N
ensure for i in 0..N: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
```

- Types: `u8 u16 u32 u64 i8 i16 i32 i64 f16 bf16 f32` . Every used buffer must be declared; unfixed buffers
  (including outputs) start arbitrary. Out-of-bounds spec indices read `0` .
- `require` reads pre-launch state; `ensure` reads post-launch state (`old(...)` reads pre-launch).
  `for v in lo..hi:` unrolls over constants.
- Operators use C precedence (`?: || && | ^ & == != < <= > >= << >> + - * / %`, unary `- ! ~` ); integers wrap; `/`
  and `%` by zero use SMT-LIB semantics; explicit casts (`u32(x)`, `f32(x)` , ...). Built-ins: `sum(k, lo, hi, e)`
  , `min` , `max` , `select` , `bits(x)` , `fabs` , `fmin` , `fmax` , `floor` , `ceil` , `trunc` , `rint` , `round`
  , `saturate` , `sqrt` .
- Floats follow Lean's IEEE model (`Sem/Float`): exact non-approximate ops round once (RNE, FTZ when enabled); `==`
  /`!=` compare bit patterns; `< <= > >=` are ordered IEEE comparisons. Operations flagged approximate by
  `Sem/ApproxRules.lean` (including fast/relaxed `fcmp` , fast-math contractions, literal `udiv` /`urem` dividends
  in `[2^32 - 128, 2^32)` , and non-constant foldable dividends `folds a` ) yield `UNKNOWN` ; non-foldable
  non-loaded 32/64-bit `udiv` /`urem` dividends emit a symbolic exclusion obligation (`noteUdivCond` /
  `udivSafeLane` ).
- Signed `int` overflow (`nsw`) is an obligation failure, so signed reductions require input bounds in `require` .

### Execution, trusted base, and limits

1. **Symbolic evaluation (`lean/AIRLean/Prove/{Exec,Codec,Simd,Run}.lean`).** Runs `Sem.Eval.prepare` over
   bit-vector DAG terms (`Symb.Formula`). `fneg` , `fabs` , `fcmp` , `fminmax` , and `fsat` bit-blast directly into
   exact QF_BV (`Prove/FloatBV.lean`, proved in `Prove/FloatBVSem.lean` ); other float ops (`+ - * /`, `fma` ,
   rounding, `sqrt` , `fdim` , `fmod` , `step` , `divide` , `fmax3` /`fmin3`/`fmedian3`, `clamp` , conversions) use
   congruence-only opaque DAG nodes (`Dag.opaque`). Symbolic branches fork and merge at barriers/collectives
   (`runEpochLoop`, `Prove/Simd.lean` ), pruning infeasible arms (`RunSem.ex_branch_pruned`). Faults and poison
   become obligations. Computed offsets `(k + ext(y)) * size` (power-of-two `size` ) compare at `y` 's width;
   scatters emit in-bounds obligations and per-byte `ite` updates with write guards (`wcond`).
2. **Race checks (`Prove/CrossRace.lean`).** Per-barrier epochs accumulate byte footprints across SIMD collective
   rounds. Gathers record read guards (`rcond`, `Prove.gatherReads_ok` ), scatters record `wcond` , and
   `Prove.raceCheck_ok` emits `O(T)` non-overlap obligations (`Phases.phased_det`). `Ctx.crossRaceCheck` emits
   inter-threadgroup device-footprint disjointness obligations (`Prove.crossRaceCheck_disjoint`).
3. **Solving.** `requires -> obligations /\ ensures` is augmented with `Symb.Prog.withDivFacts` , simplified,
   bit-blasted (`Symb.Prog.cnfS`), solved by CaDiCaL (single formula `proveOKSym` or parallel slices
   `proveOKSliced` ), and checked by Lean's verified LRAT checker (`Symb.Prog.holds_of_check_divFacts`).
4. **Concrete samples.** `--samples` random inputs run in `Sem.GroupEval` to cross-check symbolic final bytes and
   catch counterexamples even when symbolic evaluation rejects a kernel. Solver models are also validated
   concretely; any disagreement returns `UNKNOWN` .

**Proved theorems (`Prove/Sound.lean`, `Prove/CrossRace.lean` , `Prove/EquivSound.lean` ; standard Lean axioms
only):**
- `Prove.prove_sound` / `prove_sound_sliced` : sequential index-order threadgroup execution under any
  per-threadgroup schedule halts in bounds and satisfies `ensure` .
- `Prove.prove_sound_order_indep` / `prove_sound_grid` : adds threadgroup permutation independence
  (`order_exec_det`) and concurrent grid-level interleaving (`grid_det_of_runFp`, `Grid.GStep` ).
- `Prove.proveEquiv_sound` / `proveEquiv_sound_sliced` : byte-for-byte final device-memory equivalence for
  `--equiv` (sequential threadgroup order; both kernels must agree on `isTg` and fixed bytes).

**Trusted base:** Lean's AIR semantics (`Sem`), `Sem/ApproxRules.lean` , AIR parser, Apple's compiler, spec
elaboration (`Prove/Spec.lean`, `Prove/Goal.lean` ), and halting executions (`Group.loop_star`). CaDiCaL and proof
trimming are untrusted (every proof is LRAT-checked).

**Limits:** Verifies one fixed concrete launch (`grid`, `threadgroup` , buffer sizes, `--fc` ). Not symbolically
evaluated (`UNKNOWN`, or `REFUTED` by concrete samples): atomics, generic pointers, `undef` /`poison` constants,
non-power-of-two computed-offset element sizes, `ptrtoint` /`inttoptr`, non-constant `memcpy`
/`memset`/`lifetime.start`, approximate float ops, `double` , data-dependent loop trip counts, `> 512` paths per
thread/interval. Supported and proved: vectors/aggregates (`Prove/CodecSem.lean`), deterministic SIMD/quad
collectives and `simdgroup_matrix_8x8` (`Prove/SimdSem.lean`, `Prove/RunSem.lean` , `Prove/GroupSem.lean` ),
private `alloca` + `lifetime.{start,end}` , non-inlined helper calls, pointer `icmp` , constant-length `memcpy`
/`memmove`/`memset`, symbolic `switch` , exact float/int conversions and intrinsics (`Prove/PrivSem.lean`,
`Prove/IntObl.lean` , `Prove/FloatBounds.lean` ).

---

## Static 32-bit address-overflow analysis (`airlean-bin overflowcheck`)

`airlean-bin overflowcheck` (`lean/Cmd/OverflowCheck.lean`, `lean/AIRLean/Overflow/` ) finds 32-bit (or narrower)
address computations that wrap while the exact 64-bit byte offset remains in bounds, reporting the smallest
triggering buffer size and concrete trigger values without allocating large buffers on the GPU.

Tiers: a wrap found by Lean on a recorded launch's corner threads (no loaded data, no missing constants, inside
`cap` , no `nsw` /`nuw` on the wrap) is `DEFINITE` (`run_sound`, `definite_sound` ); static SAT search results are
`SUSPECT` leads.

Invocation: JSON-lines over stdin/stdout (`lake exe airlean-bin overflowcheck < request.jsonl`) taking `.ll` files
(compile with `-gline-tables-only` for `file:line` ), extracted metallib AIR, or recorded launches. Exit `1` on
`DEFINITE` , `0` otherwise, `2` usage error, `4` tool error.

Report line format:

```text
SUSPECT overflow  KERNEL  ACCESS ARG: BITS-bit OP [FLAGS] at SITE wraps (exact VALUE);
  access at SITE; needs a buffer of >= SIZE [(proved > SIZE)] (>= N elements of E B);
  trigger: NAME=VALUE [(recorded VALUE)], ... [; also wraps: OP at SITE (>= SIZE), ...]  [TAGS]
```

Tags: `data-dependent` , `mixed-width` , `16-bit only` , `64-bit sibling` (last two hidden without `--all` ;
`--no-sibling-filter` shows 64-bit siblings).

### Decision stages and SAT search

Before lowering, `Overflow/Inline.lean` inlines same-module helpers up to `maxDepth = 4` , `maxCalls = 32` ,
`maxBlocks = 256` . Then for each access:
1. **Clean:** certified interval analysis (`clean_sound`, `acc_exact` ) skips accesses proved wrap-free under the
   realism bounds.
2. **DEFINITE:** recorded launches evaluate corner threads concretely in Lean.
3. **MAYWRAP (`Overflow/Search.lean`, `Term.lean` , `Solve.lean` ):** tracks `(W, E)` per integer SSA value (`W` =
   wrapping IR bit-vector, `E` = exact 128-bit value). Dominator branch conditions, loop header phis (`init + k *
   step` or two-invariant `init + j*a + (k-j)*b` ), and `x != y` loop guards constrain both `W` and `E` . CaDiCaL
   solves for `0 <= E_off` , `E_off + size <= cap` (default 64 GiB), `sext(W_off) != E_off` , and
   `E_off + size > 2^(min(widest_narrow, 32) - 1)` , with UNSAT LRAT-checked in Lean and models verified
   concretely. Coordinate descent minimizes triggering buffer size (proving `proved > X` when `end < best` is
   UNSAT) under deterministic work budgets (`--conflicts`, `--kernel-work` , `--budget` 600 s wall cap).

Realism assumptions: `lane < 32` , `sgid < 32` , `qlane < 4` , `qgid < 256` , `lindex < 1024` , `lid < 1024` ,
`1 <= tptg <= 1024` (product `<= 1024` ), `tgid * tptg < 2^32` , grid axes `< 2^31` , total grid `<= cap` , signed
scalars/constants `>= 0` , 64-bit leaves in `[-2^40, 2^40)` , non-negative narrow `mul` /`shl` (except
negative-constant masks), non-wrapping loop counters.

**GPU confirmation (`large-stride` / `ggml` in `Verdict/Observed.lean` ):** pair the smallest aligned stride `L`
where `mult * L > INT32_MAX` /`UINT32_MAX` with an in-bounds control stride over a 1.5–4.4 GiB strided view using
small-integer exact references. `CONFIRMED` requires wrong trigger, exact control, exact CPU/contiguous reference,
matching wrong positions in a fresh process, and landing proof when the wrapped address hits earlier buffer memory.

**Limitations:** host-side truncations and host size guards (e.g. PyTorch `TensorIterator` 32-bit splits) are
invisible; minimal size covers only the accessed buffer; hard nonlinear products may hit work caps (counted as
undecided); realism bounds exclude negative strides and `> 2^31` grid axes; deep/external calls fall back
conservatively; data-dependent loads are unconstrained and tagged.

---

## Wave 1–9 formal and static analyses (`airlean-bin wavecheck`)

All Wave 1–9 static checkers, relational verifiers, and litmus gates execute inside the compiled persistent Lean 4
JSON-RPC server `airlean-bin wavecheck` (57 ops, ~0.1 ms warm latency, `lean/Cmd/WaveCheck.lean` ):

| Command / feature | Lean modules | What it checks or proves |
|---|---|---|
| `airlean metallib-audit` | `IR/Metallib.lean`, `IR/BitcodeLift.lean`, `Verdict/{Lint,MslUbLint,TileMaskLint,FrontierLint}.lean` | Pure-Lean `MTLB` binary parsing, per-function `HASH` integrity across all 9 shader kinds (`vertex`, `fragment`, `kernel`, `unspecialized`, `visible`, `stitchable`, `intersection`, `mesh`, `object`), bitcode lifting, and static AIR lints |
| `airlean verify-det` | `Prove/DeterminismCert.lean` | Certifies strict bit-exact DRF kernels (`--mode strict`, rejecting float atomics) or bounded-drift float-atomic kernels (`--mode bounded`), and refutes nondeterministic witnesses |
| `airlean webgpu-gate` | `Prove/{GuardAudit,RobustnessCert,ExecBudget,SpinDeadlock}.lean`, `IR/Parse.lean` | Naga/Tint-translated AIR admission gate (zero-length underflow, signed bounds bypasses, robustness, execution budget, spin deadlocks, empty `asm sideeffect`) |
| `airlean const-time` | `Taint/ConstTimeCheck.lean` | Static secret-taint leads capped at `SUSPECT` (`taintOnly_never_definite`); `DEFINITE` secret branch/address/select leaks require concrete two-run relational witnesses |
| `airlean air-reduce` | `IR/Reduce.lean` | Backward slicing around a target line, branch simplification, and DCE preserving CFG well-formedness (`reduceStep_preserves_wfCFG`, `backwardSlice_preserves_target`) |
| `airlean check-batch-invariant` | `Prove/BatchInv.lean`, `Cmd/NativeChecks.lean` | Checks `B=1` vs `B=K` PSO switches, threadgroup-size shifts, non-linear grid scaling, and ordered reduction-tree congruence |
| Cross-chip portability & ABI | `Verdict/{PortabilityCheck,AbiLayout,HwProfiles}.lean` | `--target-profile SLUG\|all` checks M1/M2 48 KiB TG cliff, M5/M6 `> 64 KiB`, FTZ, `ls_tg`, and NAX; `airlean kernel --abi-schema FILE` checks C/C++/JSON struct layouts; `--auto` synthesizes specs from `AirInfo`; `--tg-sweep` tests `{1, 7, 16, 32, 64, 256, 1024}` |
| `airlean verify-opt` extensions | `Verdict/{OptTraceGate,CpuRefGate,RepairHint}.lean`, `Prove/{DualAd,FpExtract}.lean` | Trace gates (`--trace`), CPU IR refs (`--cpu-ref`), forward-mode symbolic AD (`--dual-ad`), automatic FP certificate extraction under `--equiv-tier bounded-error`, and structured `repair_hints` |
| `airlean hw-litmus` | `Model/Litmus.lean`, `Verdict/LitmusGate.lean` | Generates MSL weak-memory litmus tests (`MP`, `SB`, `LB`, `IRIW`, `CoRR`, `WRC`, `RWC`) across scopes/orders/fences; separates spec violations from `HwProfiles` drift with multi-run reproducibility (`litmusGate_single_run_never_confirmed`) |
| Domain checkers (`wavecheck`) | `Sem/{MeshState,QuadUniform,TexelRace,QuantFormat}.lean`, `Hazard/{RenderFeedback,AccelOrder,Mtl4Order,FrameRing,Remanence}.lean`, `Api/{IosurfaceCheck,ArgBufCheck,FenceRules,HostLifecycle}.lean`, `Overflow/BitRevKnownBits.lean`, `Verdict/{SortCheck,AlgoOracle}.lean`, `Check/AllocRing.lean`, `Prove/{BlockPack,RepackRoundtrip}.lean` | Graphics/mesh/quad-uniformity/texel-race, raytracing BLAS/TLAS/IFT/scratch ordering, video/IOSurface NV12/P010 planes, DSP/FFT bit-reversal known-bits, parallel sort/scan/histogram/ring-allocator oracles, Metal 4 barriers/allocators, bindless argument buffers, frame-ring/remanence/fences/host-lifecycle, and quantized block packing/repacking |

All proofs are listed in [lean.md](lean.md) .

---

## Finding tiers and false-positive rules

AIRLean's first rule is **no false positives by design**. Hardware-measured rules are unlocked per build by
declarative profiles in `lean/profiles/*.json` (8 profiles: 4 full 9/9 on Apple M4 Pro / macOS 27.2, Apple M5 Pro /
macOS 27.3 `26c62` /`26c91`, and Apple M6 / macOS 27.2; 4 partial 7/9 on Apple M1 and M2 / macOS 26.7 and 27.2; see
[compat.md](compat.md#tested-hardware-profiles) ). Verdicts still rest on the trust base (recorder, AIR parser,
Lean runtime, GPU observation inputs, measured hardware facts). When AIRLean cannot verify a finding, it stays
`SUSPECT` .

### Tiers

![AIRLean verdict tiers](assets/tiers.svg)

| Tier | Meaning |
|---|---|
| `CONFIRMED` | Observed on the real GPU under the producer's rule ([Tier guards](#tier-guards)): shader validation on exact inputs; nondeterministic outputs without atomics, OOB, or pointer fixups; GPU-vs-AIR exact/format-signature/merged-load mismatch; or all [fuzzer conditions](#fuzzer-confirmed-conditions) |
| `DEFINITE` | Undefined behaviour on the recorded launch with real inputs: stage B found a concrete path with no generated data in any address, branch condition, or divisor (surviving multi-fill re-runs when generated bytes are read), or a rule-based checker (stage C, inter-dispatch, Metal API, float-CAS lint, launch check) proved its rule |
| `SUSPECT` | Everything else: depends on generated data, schedule, unguaranteed hardware behaviour, or an unmodelled construct. Leads, not confirmed bugs |

A finding keeps `CONFIRMED` or `DEFINITE` only when a Lean checker decided it ([Tier guards](#tier-guards));
otherwise it drops to `SUSPECT` with `details.lean = "no checker: <why>"` . Only `CONFIRMED` and `DEFINITE` print
by default and return exit `1` ([usage.md#exit-codes](usage.md#exit-codes); override with `--fail-on` ). Findings
labelled `documented behaviour` keep their tier unless suppressed. `SUSPECT` prints with `--all` .

### What to do with a finding

Each entry ends with an action line (`advice` in
[lean/AIRLean/Verdict/Guards.lean](../lean/AIRLean/Verdict/Guards.lean) ): per-kind advice for your own kernel (and
always for `internal-invariant` , `gpu-interp-mismatch` , `unresolved-pointer` , and `dispatch-race` ), or
upgrade/upstream-report guidance for library or Apple framework owners.

| Tier | Action |
|---|---|
| `CONFIRMED` | GPU observed it. Fix the kernel or launch and re-run until gone |
| `DEFINITE` | UB on the recorded launch with real inputs. Fix it even when silent on this GPU ([Silent undefined behaviour](#silent-undefined-behaviour)) |
| `SUSPECT` | Verify whether it is real. `--triage` settles stage B races and OOBs ([SUSPECT auto-triage](#suspect-auto-triage---triage)); inspect `details` and rules below for others |
| `internal-invariant` | Bug in AIRLean ([Tier guards](#tier-guards)); report with the `--json` document |

For library kernels (`[library mlx 0.32.4]`, etc.):
1. Check [bugs.md](bugs.md) and upstream issues/PRs; re-test on the latest release or `main` (`known bug:` lines
   note family matches, [Known-bug labels](#known-bug-labels) ).
2. Reproduce through the public API in a fresh process ([Confirming a new finding](#confirming-a-new-finding)),
   noting if silent.
3. Follow the project's AI-report and security-disclosure policies (OOB writes from public API args may be security
   issues).
4. File facts and a minimal repro (library version, kernel, launch dims, printed finding, root cause), never raw
   recordings (they contain buffer contents).
5. File one issue per root cause ([Grouping](#grouping)).

### Silent undefined behaviour

Tier reflects certainty of UB, not visible corruption. Uninitialised threadgroup reads (M4 Pro reads `0` ),
mismatched barriers, or shader-validation-reported OOB reads that do not alter output are still `DEFINITE`
/`CONFIRMED` because another chip, OS, or compiler can miscompile them; note them as **silent** when reporting.
Exception: threads returning before a barrier (`barrier-divergence`) stay `SUSPECT` because exited threads do not
block barriers on Apple GPUs.

### SUSPECT by design

Classes that permanently stay `SUSPECT` because neither hardware nor MSL promises the claimed failure, or because
verification cannot decide them ([lean.md](lean.md)):

| Class | Reason |
|---|---|
| Apple code (MPS, MPSGraph) | No source, AIR model unchecked against Apple's compiler, cannot separate faults from internal contracts (`Verdict/Guards.lean`, [Apple code](#apple-code)) |
| Approximate value in address, branch, or divisor | Bit-exact GPU output unknown: fast-math, `air.dot`, half division by non-exact constant, untabled transcendents. Measured tables, `--rcp`, and `Sem/SpecUlp.lean` ULP intervals restore exactness where proved |
| Fault depending on memory read after an OOB store | Hardware may corrupt a neighbour or later load ([apple-gpu.md](apple-gpu.md) 3.1). Replay drops the store and taints later loads; earlier or load-independent faults stay confirmed |
| Spin-wait released only by a later threadgroup | No cross-threadgroup forward progress guarantee (`occupancy-hang`); findings past the spin are "cannot check". Releases by earlier threadgroups replay up to 1,024 threadgroups |
| Schedule-dependent values | Contended atomic returns, identical-byte write/write, intra-SIMD-group conflicts, early-return barrier divergence |
| Data-only integer overflow, garbage `* +/-0`, constant fill of inactive lanes | Hardware wraps or result is invariant for finite garbage |
| Texture faults; non-buffer-backed texture reads | Out-of-range texture accesses are defined (MSL 2.2); `sample`/`gather` and non-buffer texels are unknown |
| `precision-loss` | Shadow-precision leads only |
| `DEFINITE` from GPU observations (stage A, stage D, live validation) | Observations only produce `CONFIRMED` |

Classes currently `SUSPECT` due to checker scope limits ([lean.md](lean.md)):

| Class | Current limit |
|---|---|
| Stage B rules outside `airlean-check` | Only the 22 replayable rules in `Cmd/AirCheck.lean` and `Check/Replay.lean` replay; others stay `SUSPECT` (`details.lean_tier`) |
| Fast fp32 division off index paths or without verified FTZ `--rcp` | Witness replay accepts `--rcp` on verified `allows_measured_tags=True, fp32_ftz=True` profiles for computed-divisor index-path divisions (`details.math_tables = True`); otherwise unknown/`SUSPECT` |
| Incomplete/truncated/ordered fence or atomic races | `Check/SyncRace.lean` (`judgeSync`, `checkCutB`) requires complete, exact, untruncated runs without tainted pre-fence control |
| Launch writing a buffer-backed texture | Witness replay does not model texture writes back to the backing buffer |
| Value-dependent `simdgroup_matrix` claims without `--math` | Requires measured tables (`airlean setup`) |
| Replay resource limits | `> 2,000,000` steps/thread, call depth `> 256`, `> 1,024` earlier threadgroups, or `maxBytes`/`moveCap`/`traceCap` (`airlean verify --max-*` / `AIRLEAN_REPLAY_MAX_*`) |

### Tier guards

Every `CONFIRMED` or `DEFINITE` finding must satisfy its producer's rule in `lake exe airlean-bin verdictcheck`
(`lean/AIRLean/Verdict/Guards.lean`, `lean/Cmd/VerdictCheck.lean` ; zero Python fallback), invoked across every
stage and final merge in `lean/AIRLean/Native/Pipeline.lean` and `lean/Cmd/NativeChecks.lean` . Rule violations
become `SUSPECT` `internal-invariant` (raising `TierInvariantError` under pytest); unrecognised producers cap at
`SUSPECT` ; missing/stale `verdictcheck` exits `4` . Passing findings receive `details.verdict = "lean"` and
`details.trust` , and must match a per-run seal record in `AIRLEAN_SEAL_LOG` (`Verdict/Seal.lean`,
`Rec/DeciderCert.lean` ; mismatch exits `4` ). On unprofiled builds or partial profiles missing the required
verification, `hwGate` (`Verdict/HwProfiles.lean`) caps `measuredRules` , `measuredSources` (`diffexec`, `fuzz` ,
`op-cpu-check` ), and `measured` /`math_tables` findings at `SUSPECT` (`details.untested_hardware`,
`details.untested_tier` ); spec-only findings keep their tier. Apple code (`details.apple_code` or `/System/` ) is
capped at `SUSPECT` before producer rules run.

| Producer (`source`) | Allowed kinds & tiers | Required evidence |
|---|---|---|
| `sem` (stage B) | any, `DEFINITE` | Modelled pipeline (`notInterpreted` rejects `(unsupported)` except `textures-bound(unsupported)` and `raytracing(unsupported)`; complete `function-table(unsupported)` rewrites to `function-table`); OOB lies outside allocation (`offset`, `bytes`, `size`), dead allocation, or `constant-write`; race has two distinct threads; `non-resident` capped at `SUSPECT` here |
| `sem`, `symb` | `oob-read`/`oob-write`, `CONFIRMED` | `inputs_exact` plus `observed = gpu-validation` or `neighbour-fill` (`fill.observed`) |
| `symb` (stage C) | any, `DEFINITE` | Witness threadgroup reproduced by stage B (`witness_tg`, `symb_condition`) plus `sem` rule |
| `lint` | `float-cas-compare`, `DEFINITE` | Compare-exchange line and `fcmp` predicate |
| `launch` | `launch-limit`, `DEFINITE` | Grid axis `>= 2^32` threads with `threadgroups_executed < threadgroups_launched` |
| `tensor-op` | `launch-limit` `DEFINITE`; others as `sem` | Metal 4 `matmul2d` (including `_v3`) / `convolution2d` `scope_simdgroups != launch_simdgroups` (`Sem/Tensor.lean`) plus `sem` rule |
| `hazard-launch` | `launch-limit`, `DEFINITE`/`CONFIRMED` | `tpt > maxTotalThreadsPerThreadgroup` or `1024` (`CONFIRMED` also requires `replay_skipped`); TG memory `> tg_limit` (48 KiB M1/M2, 64 KiB M4 Pro/M5 Pro/M6): `DEFINITE` only |
| `hazard` | `dispatch-race`, `DEFINITE`/`CONFIRMED` | Measured unordered relation (`HazardRules.measured`), matching `details.rule` (`dispatch-race` vs `dispatch-race-war-waw`), conflicting bytes, two operations; `CONFIRMED` needs pair replay (`replay.status == "ok"`) differing from stable serialized run |
| `hazard-sem` (preview) | `race`, `DEFINITE` | `sem` rule, no generated bytes read |
| `hazard-gpu-error` | `gpu-error`, `CONFIRMED` | Program-caused error code and later GPU work binding its buffers |
| `hazard-host` (preview) | `host-race`, `DEFINITE` | CPU read of GPU-written byte while command buffer is Committed/Scheduled |
| `hazard-unwritten` (preview) | `unwritten-read`, `DEFINITE` | Unwritten `bytes`, `use`, reader distinct from producer |
| `gpu-validation` (stage A) | `oob-read`/`oob-write`/`stack-overflow`/`misaligned`, `CONFIRMED` | `gpuValidationRule` checks kind, `CONFIRMED`, `inputs_exact`, `raw`. `StageA.validationTier` (`Verdict/StageA.lean`) demotes late reports from other/previous replays (unless repeated in a fresh process), GPU-address reports when `may_form_pointers != some false`, and replays with data-ambiguous fixups. `lean/ffi/metal_host.m` applies only stage B's fixups and restores `maxCallStackDepth` and buffer offsets |
| `gpu-nondeterminism` (stage A) | `race`, `CONFIRMED` | `gpuNondeterminismRule` checks `inputs_exact` and differing `buffers` (excluding rewritten pointers); `StageA.nondetTier` also requires `atomics == some false`, no validation OOB, and no pointer fixups |
| `diffexec` (stage D) | `gpu-interp-mismatch`, `CONFIRMED` | Exact path without caps; or format signature on all elements (`>= 2` on approx path) without blocking caps (`interpreter findings`, `atomics`, `pointer fixups`, `tensor operations`); or confirmed merged-load model |
| `diffexec` | `misaligned`, `CONFIRMED` | `observed` and merged-load rounding |
| `api-lifetime` (preview) | `use-after-free`, `DEFINITE` | Dealloc (not purgeable) under committed unretained CB below Completed accessing buffer; no signals/seen-done unless `committed_after_free` |
| `api-concurrent` (preview) | `api-concurrent-use`, `DEFINITE` | Two distinct known thread IDs |
| `api-validation` (preview) | curated kind, `DEFINITE` | Curated Metal API-validation message (`Api/ApiRules.lean`, `apicheck`) |
| `api-residency` (preview) | `non-resident`, `DEFINITE` | `exact_address`, `residency_complete` (`apicheck` / `NativeChecks.lean`), replayed by `airlean-check` |
| `precision` (preview) | `precision-loss`, `SUSPECT` only | Never above `SUSPECT` |
| `live-validation` (preview) | `oob-read`/`oob-write`, `CONFIRMED` | First report (`order = 0`), OOB kind, non-Apple code, unique code across runs (`Verdict/StageA.lean`) |
| `non-interference` | `outside-view-read`, `CONFIRMED` | `inputs_exact`, `differs`, `reps >= 3` (`Observed.lean`), `abab_stable`, `fresh = REPRODUCED` |
| `layout-replay` | `layout-mismatch`, `CONFIRMED` | `exact_op`, no NaN/Inf, `differs`, `reps >= 3`, `abab_stable`, `fresh = REPRODUCED` |
| `build-fail` | `kernel-build-failed`, `DEFINITE` | Non-Apple library/caller, exit matches recorded build error (`matched_exit`) |
| `op-cpu-check` | `numeric`, `CONFIRMED` | Non-Apple, `dispatches_in_call = 1`, `reps = 3`, `cpu_within`, `lean_confirmed` (`fuzzcheck`), `fresh = REPRODUCED` |
| `kernel-identity` | `kernel-identity-mismatch`, `DEFINITE` | Non-Apple, `lazy = false`, `ambiguous = false`, `dispatches_in_call = 1` |

**Lean deciders (`leanGap` in `Verdict/Guards.lean` ):**
- Stage B (`sem`, `tensor-op` , `hazard-sem` , `api-residency` ): `airlean-check` (`Cmd/AirCheck.lean`) replays all
  22 replayable rules (`out-of-bounds`, `null-access` , `dead-object` , `constant-write` , `div-by-zero` ,
  `sdiv-overflow` , `unreachable` , `poison-use` , `race-threadgroup` , `race-device` , `race-relaxed-flag` ,
  `race-texture` , `barrier-divergence` , `simdgroup-barrier-divergence` , `misaligned` , `inactive-lane-use` ,
  `uninit-use` , `stale-tensor-use` , `tensor-op-scope` , `tensor-op-uniform` , `non-resident` , `infinite-loop` ),
  or GPU validation confirms OOB.
- Stage C: `leaneval --symb` / `symbcheck` (`details.symbcheck`).
- Inter-dispatch (`hazard*`): `hazardcheck` (`details.lean = "hazardcheck"`).
- API (`api-lifetime`, `api-concurrent` , `api-validation` ) and `launch` : `apicheck` / `verdictcheck` + seal log.
- `lint` , `build-fail` , `kernel-identity` : `verdictcheck` (`details.lean = "verified: ..."`).
- GPU-observed (`gpu-validation`, `gpu-nondeterminism` , `diffexec` , `live-validation` , `non-interference` ,
  `layout-replay` , `op-cpu-check` , plus the 15 `Verdict/Observed.lean` paths: `gpu-error` , `worker-crash` ,
  `metamorphic` , `boundary-rows` , `large-stride` , `large-tensor` , `ggml` , `fuzz` , `harness` , `call-order` ,
  `non-interference` , `layout-replay` , `random-invariant` , `ggml-exact` , `fused-dag` ): `verdictcheck` .

Additional finding kinds in `airlean/analyze.py` `KINDS` : `inactive-lane-read` , `int-overflow` , `nan-introduced`
, `output-not-written` , `stack-overflow` , `undef-use` , `uninit-read` , `gpu-validation` , and `unsupported`
(non-bug stop records). Historical Lean re-check on known bugs confirmed 68 of 70 `CONFIRMED` /`DEFINITE` findings,
refuted 0, and kept controls clean (2 `SUSPECT` by design;
[apple-gpu.md](apple-gpu.md#lean-re-check-of-the-known-findings) ).

#### Rule ids

Canonical table `ruleIds` in [lean/AIRLean/Verdict/RuleIds.lean](../lean/AIRLean/Verdict/RuleIds.lean) (checked by
`AIRLean.Sem.RuleIdsCited` and `airlean-test native-suite` ):

| Rule id | Basis |
|---|---|
| `out-of-bounds` | LangRef load/store/memcpy outside backing object is UB |
| `null-access` | LangRef access through null or invalid pointer is UB |
| `gep-roundtrip` | LangRef `getelementptr inbounds` leaving object is poison even if brought back (`SUSPECT` only) |
| `dead-object` | LangRef `llvm.lifetime.end` access outside lifetime is UB |
| `constant-write` | MSL 4.1 writing `constant` address space is UB |
| `misaligned` | LangRef load/store below stated `align` is UB |
| `race-threadgroup` | MSL conflicting non-atomic accesses in one threadgroup without barrier (`Model/Epoch.lean`) |
| `race-device` | MSL conflicting non-atomic accesses across threadgroups without release/acquire happens-before |
| `race-relaxed-flag` | MSL relaxed atomics do not order plain accesses; weak MP MEASURED on M4 Pro ([apple-gpu.md](apple-gpu.md) 2) |
| `race-texture` | MSL 6.10.1 conflicting texture accesses in one threadgroup without `mem_texture` barrier |
| `barrier-divergence` | MSL `threadgroup_barrier` requires all threads of threadgroup (`Model/Barriers.lean`) |
| `simdgroup-barrier-divergence` | MSL 6.10.1 `simdgroup_barrier` requires all lanes of SIMD-group |
| `poison-use` | LangRef poison (`nsw`/`nuw`/`exact`, shift `>=` width, `fptoi` OOR, `undef`) in address/branch/divisor |
| `uninit-use` | LangRef uninitialised read (`undef`) in address/branch/divisor |
| `inactive-lane-use` | MSL SIMD-group read from inactive lane in address/branch/divisor |
| `stale-tensor-use` | Read past bound tensor storage used in address/branch/divisor or store into tensor (`oob-tensor`) |
| `div-by-zero` | LangRef `udiv`/`sdiv`/`urem`/`srem` zero divisor is immediate UB |
| `sdiv-overflow` | LangRef `sdiv`/`srem` `INT_MIN / -1` is immediate UB |
| `unreachable` | LangRef executing `unreachable` is UB |
| `non-resident` | Metal GPU-address-only resource must be made resident (`useResource`/`useHeap`/residency set) |
| `infinite-loop` | Repeating register state reading only unwritten memory; side-effect-free loops are also LangRef `mustprogress` UB |
| `tensor-op-scope` | `MPPTensorOpsMatMul2d.h`: dispatched SIMD-groups != `execution_simdgroups<N>` is UB |
| `tensor-op-uniform` | `MPPTensorOpsMatMul2d.h`: every thread in execution scope must enter the op |
| `grid-axis-wrap` | MEASURED (M4 Pro): grid axis wraps mod `2^32`, dropping threadgroups silently ([apple-gpu.md](apple-gpu.md) 6) |
| `launch-threads` | MEASURED (M4 Pro): `tpt` over pipeline/device limit silently skips dispatch ([apple-gpu.md](apple-gpu.md) 6) |
| `launch-tg-memory` | MEASURED (M4 Pro): threadgroup memory over profile ceiling is silently corrupted ([apple-gpu.md](apple-gpu.md) 6) |
| `dispatch-race` | Metal command ordering: unordered conflicting GPU ops (RAW present) in a MEASURED overlapping relation ([apple-gpu.md](apple-gpu.md) 6) |
| `dispatch-race-war-waw` | `dispatch-race` with WAR/WAW differing bytes only (MEASURED; preview; review target `1.1.0`) |
| `host-race` | Metal CPU read of in-flight GPU-written byte whose value changes (preview; review target `1.1.0`) |
| `unwritten-read` | MLX `mx.fast.metal_kernel` unwritten output read by later dispatch (preview; review target `1.1.0`) |
| `gpu-error` | Metal command buffer ended `MTLCommandBufferStatusError` and later work bound its buffers |
| `gpu-interp-mismatch` | MEASURED (M4 Pro): deterministic GPU output differs from Lean evaluator on exact inputs |
| `format-signature` | MEASURED (M4 Pro): stored bits match the other 16-bit float format ([apple-gpu.md](apple-gpu.md) 4.8) |
| `misaligned-merged-load` | MEASURED (M4 Pro): GPU output matches merged misaligned load rounding ([apple-gpu.md](apple-gpu.md) 3.4) |

### Preview gate

New kinds, producers (`details["source"]`), rules (`details["rule"]`), promotions (`details["observed"]`), or paths
(`details["via"]`) start in `previewTable` (`lean/AIRLean/Verdict/Guards.lean`, enforced by `verdictcheck` in
`Native/Pipeline.lean` ). Without `--preview` , their `CONFIRMED` /`DEFINITE` findings drop to `SUSPECT` (saving
`details.preview_tier` and `details.preview` ; promotion-only entries fall back to `details.promoted_from` ). An
entry graduates after one minor release with zero `CONFIRMED` /`DEFINITE` findings on controls and zero false
positives on at least one library test suite under `--preview` (`special-values`, `boundary-rows` , and `tensor-op`
have graduated).

Remaining 14 preview entries (all added in `0.1.0` , review target `1.1.0` ):

| Entry | What |
|---|---|
| `hazard-sem` | `race` findings from inter-dispatch all-threadgroup access-set runs |
| `dispatch-race-war-waw` | WAR/WAW-only dispatch races |
| `neighbour-fill` | [Neighbour-fill confirmation](#neighbour-fill-confirmation) |
| `host-race` | [Inter-dispatch findings](#inter-dispatch-findings) |
| `hazard-unwritten` | `unwritten-read` check |
| `oob-annotated` | Reads past program-declared `client.extent` ranges |
| `api-lifetime`, `api-concurrent`, `api-validation` | [Metal API findings](#metal-api-findings-preview) |
| `non-resident` | Residency check |
| `infinite-loop` | Proven non-termination |
| `precision` | Shadow-precision mode (`SUSPECT` only) |
| `linked-pipeline` | Path (`details["via"]`): rebuilt/joined pipelines with linked functions |
| `live-validation` | [Live validation](#live-validation) |

### Rules that prevent false positives

Enforced in `lean/AIRLean/` and tested in `lean/CmdTest/NativeSuite*.lean` and `tests/test_airlean.py` . Never
filter by kernel name; fix the evaluator or tier rule and add a row to [bugs.md](bugs.md) section C. Hardware rules
labelled "M4 Pro" are gated per build by `lean/profiles/*.json` via `hwGate`
([compat.md](compat.md#tested-hardware-profiles)).

| Rule | Motivation and mechanism |
|---|---|
| GPU validation requires `inputs_exact` | Stale snapshots caused MLX merge sort to compute bogus threadgroup indices |
| Same-value or identical-last-value write/write is harmless | MLX FFT clamped writes and PyTorch int8 matmul epilogue zero-then-diagonal writes; decided per byte at epoch end |
| Device buffers = whole `MTLBuffer`; old AIR `[[threadgroup(n)]]` = addrspace 3 | MLX negative-stride views read before binding offset; AIR 2.6 encoded TG memory as `air.buffer` addrspace 3 |
| Analyse only recorded launches; report poison only at use; data-only overflow is `SUSPECT` | Synthetic launch sizes invent races; LLVM hoists unused `nsw`; MLX int64 `sum` wraps on hardware (`DEFINITE` only at address/branch/divisor) |
| Garbage branch matters only if its region may write device memory | MLX `contig_scan_inclusive_logaddexp` scans unused SIMD slots; static check up to immediate post-dominator |
| Implicit taint through memory + multi-fill re-run | Tainted branches taint region may-write sets; tainted-address stores taint base allocation (`Taint/TaintNIFull.lean`). Launches with generated bytes must reproduce across 3 alternative fills |
| RMW keeps old value's taint; contended atomic returns are tainted | PyTorch decoupled look-back `atomic_fetch_add` on unknown counters; schedule-dependent returns taint dependent addresses/branches/divisors (`Model/Atomics.lean`); spin-waits clear taint at loop exit |
| Racing read matters only at observable use | PyTorch in-place `torch.fft.fftn` surplus threads read overwritten rows with stores gated off; plain load racing with an earlier write stays `SUSPECT` until reaching device store/address/branch/divisor |
| Device-scope release/acquire atomics and fences order cross-TG accesses | Vector clocks track device/system-scope `mem_device` release/acq_rel/seq_cst ops; threadgroup scope, missing `mem_device`, or `threadgroup_barrier(mem_device)` do not synchronize (`race-relaxed-flag`) |
| Later-TG spin-wait is `SUSPECT` `occupancy-hang` | Evaluator parks blocked threadgroups and runs later ones; host-signalled spins (MLX `fence_wait`) stop as `SUSPECT` `nonterminating` |
| Approximate values are taint (with measured/interval exceptions) | Fast `fdiv`, `air.fast_*`, transcendents, `air.dot`, narrow-operand `sqrt`/`rsqrt`/`1/x`, half `min`/`max`/select with inexact constant, raytracing outputs (`Sem/Raytracing.lean`), and rasterizer `[[stage_in]]` (`Sem/Render.lean`) carry `Lvl.apx`. Exceptions: verified `--math` tables, verified FTZ `--rcp` index-path fast `fdiv`, `Sem/SpecUlp.lean` sound ULP intervals, `Sem/PackedFloat.lean`, and verified bit-exact tensor types (`Sem/Tensor.lean`) |
| Flush fp32 product/quotient/FMA before rounding (`Float.tinyFix`) | M4 Pro flushes values `< 2^-126` on exact value before rounding ([apple-gpu.md](apple-gpu.md) 4.3) |
| Same-SIMD-group conflicts are `SUSPECT`; early return before barrier is `SUSPECT` `barrier-divergence` | Convergent intra-SIMD store-then-load was never stale on M4 Pro; exited threads do not block barriers on Apple GPUs (`Model/Barriers.lean`) |
| Two-word int64 atomic adds are `SUSPECT` `atomic64-emulation` | PyTorch `c10::metal::AtomicType<long>::atomic_add` is not 64-bit atomic |
| `oob-tensor` vs `oob-annotated` | PyTorch read-only aten storage extents (`BufferBinding.extent`) catch reads past tensor storage inside padded `MTLBuffer`s (`DEFINITE` on exact extent + observable use); `airlean.client.extent` uses `oob-annotated` (preview, never `CONFIRMED`) |
| `freeze` keeps inactive-lane/stale garbage; exclusive SIMD prefix excludes own lane | Catches Inductor 64-bit emulated `simd_*` bugs (`pytorch#207536`); fixes ggml `kernel_cumsum_blk_f32` FP |
| Garbage `* +/-0` and constant inactive-lane fill operands are `SUSPECT` | MLX `affine_qvm_*` zero-scaled lanes; PyTorch `torch.nonzero` `simd_shuffle_and_fill_up(v, 0, d)` |
| Stored GPU pointers resolved by holder type (`Rec/Case.lean` `pointerHolder`) | Avoids false fixups in float/bool/narrow-int buffers; unresolved raw GPU addresses report `SUSPECT` `unresolved-pointer` |
| `setBuffer:nil` = null pointer; unbound index = `SUSPECT` | PyTorch `fused_adam_*` null checks pass (`nil_buffers`); never-bound indices never yield `DEFINITE` null access |
| In-bounds access via out-of-object GEP is `SUSPECT` `gep-roundtrip` | PyTorch/MLX `block_sort` intermediate pointer arithmetic |
| Element-aligned misaligned load is `SUSPECT` unless stage D confirms merged-load rounding | Apple GPUs load elements at natural alignment unless merged ([apple-gpu.md](apple-gpu.md) 3.4) |
| Float CAS loop with `fcmp` is `DEFINITE` `float-cas-compare`; thread-dependent barrier is `SUSPECT` `lint-lead` | `Verdict/Lint.lean` catches bit-vs-float CAS loops (`+0 == -0`, NaN); `Verdict/BarrierLint.lean` emits leads only |
| Short `setBytes` checked by byte bounds; `DEFINITE` OOB carries `primitive` and `input_controllable` | Stage B uses exact `BytesBinding.data` length (no false prefix-struct lint); `Cmd/NativeChecks.lean` classifies OOB primitives and single-byte address-perturbation controllability for SARIF without changing tiers |

### Inter-dispatch findings

Decided by `lake exe airlean-bin hazardcheck` (`lean/AIRLean/Hazard/CmdOrder.lean`, `HazardRules.lean` ,
`Cmd/HazardExtCmd.lean` ):

| Kind | `CONFIRMED` | `DEFINITE` | `SUSPECT` |
|---|---|---|---|
| `dispatch-race` | `DEFINITE` + concurrent-encoder pair replay differs from stable barrier run | Unordered pair in a MEASURED overlapping relation (`HazardRules.measured`), complete/untainted conflicting bytes, written value differs | Buffer-level overlap only, tainted/sampled (`> 65,536` TGs or `> 256 MiB` access set), same-value writes, partial barriers, two Metal 3 encoders in one CB, timing-serialized CBs, unknown queue, blit ahead of dispatch in one queue, two blits, dispatch then ICB in concurrent encoder |
| `launch-limit` | Sentinel replay leaves all buffers unchanged while in-limit control changes bytes | `tpt > maxTotalThreadsPerThreadgroup` or `1024`; TG memory `> tg_limit` (48 KiB M1/M2, 64 KiB M4 Pro/M5 Pro/M6) | TG memory between 32 KiB and `tg_limit` |
| `gpu-error` | CB ended `MTLCommandBufferStatusError` (`error_class` in JSON) and later work bound its buffers | - | Error status with no later buffer use |
| `host-race` (preview) | - | Guard-mode trap (`MTLREC_GUARD=1`) shows CPU reading a byte written by an in-flight CB with a differing exact value, no events/atomics/fences/volatile, no guard syscall failure | CPU write, blit, unknown/tainted access set, unknown status, event sync |
| `unwritten-read` (preview) | - | `mx.fast.metal_kernel` (`custom_kernel_` with source) leaves output bytes unwritten, no earlier CB writer, later dispatch uses them (store/address/divisor/device-store-controlling branch), snapshots match kernel output, untainted, reader does not write those bytes (max 64 producers, 2 readers/shape; follows 1 blit copy) | Missing/mismatched snapshots, tainted use, generated reader inputs, reader writes those bytes |

**Ordering rules (`Hazard/CmdOrder.lean`, erring toward ordered):**
- Serial compute/blit encoders order commands; concurrent encoders require a buffer-covering memory barrier
  (texture/other-resource barriers give `SUSPECT` `concurrent-encoder-partial-barrier` ).
- Serial-encoder ICB commands in one `executeCommandsInBuffer` call without `setBarrier` are unordered
  (`icb-call`); separate calls are ordered (pre-2.2 recordings without `icb_call` treat serial pairs as ordered).
- Across Metal 3 encoders/CBs on one queue, only untracked buffers race (passes sharing any tracked buffer with at
  least one writable binding order as a whole); tracked cross-queue pairs stay `SUSPECT` (`cross-queue-tracked`).
- Two Metal 3 encoders in one CB without a fence stay `SUSPECT` (`cross-encoder`); two Metal 4 compute encoders in
  one CB without a barrier/fence (`cross-encoder-mtl4`) can reach `DEFINITE` /`CONFIRMED` (mixed Metal 3/4,
  blits/ICBs, and `vis = 0` barriers stay `SUSPECT` ).
- Fences, events, and host waits (`waitUntilCompleted`, final `status` , shared events) chain in either direction;
  timing-completed CBs without host observation stay `SUSPECT` (`*-serialized`).
- AIR pre-filtering drops read/read, constant, unused, stale undeclared, and function-constant-disabled bindings,
  plus uncommitted CBs. Pointer-scan fixups and `useResource` buffers apply only when `Verdict/AirInfo.lean` shows
  the AIR can form pointers from data.

### Metal API findings (preview)

Decided by `lake exe airlean-bin apicheck` (`lean/Cmd/ApiCheck.lean`, `lean/AIRLean/Api/ApiRules.lean` ).
Preview-gated (`SUSPECT` without `--preview` ); never `CONFIRMED` .

| Kind | `DEFINITE` | `SUSPECT` |
|---|---|---|
| `use-after-free` | Buffer deallocated while a committed, incomplete unretained CB accesses it (blit or declared/used kernel binding), and either committed after free or no host wait/completion/status/event/CPU-visible memory sync could reveal completion | Made purgeable, possible completion signal, or binding undeclared/unused/`useResource`/no AIR |
| `api-concurrent-use` | Two threads concurrently inside hooked methods of one compute or blit encoder | - |
| `non-resident` | Kernel accessed non-resident buffer via exact GPU address with complete `MTLREC_CENSUS=1` and no later residency call on that encoder; promoted by `apicheck`/`NativeChecks.lean` (`api-residency`) and witness-replayed by `airlean-check` | Tainted address or incomplete census (`details.residency_incomplete`) |

Under `record(..., api_validation=True)` or `MTL_DEBUG_LAYER=1` , curated Metal API-validation stderr messages
(last 64 KiB; `Api/ApiRules.lean` ) emit `DEFINITE` `api-validation` findings (destroyed-while-required
`use-after-free` , missing buffer binding `gpu-validation` ; style warnings ignored). The recorder holds weak
buffer references (strong only while snapshotting until commit, or completion under `MTLREC_AFTER=1` ).

### Non-termination (preview)

A thread exceeding stage B's step cap reports `SUSPECT` `nonterminating` , unless stage B (`Sem/Finder.lean`)
proves an `infinite-loop` via Brent cycle detection (up to 65,536 block entries, bitwise float equality) where
every cycle value/branch is exact, no atomic/fence/barrier/SIMD/defined call/allocation runs, every load reads
constant, unwritten device/TG, or cycle-unwritten private memory, and no OOB write occurred. Replayed by
`airlean-check` (`Cmd/AirCheck.lean`); preview-gated.

### Precision (`analyze --precision`)

Opt-in run over exact-input launches (1 per kernel/code, max 50) in `leaneval --precision` tracking exact rational
shadows (binary64 for `sqrt` /`exp`/`log` or `> 4,096` -bit rationals) across float arithmetic, conversions,
`select` , phis, `fma` , `sqrt` , `fabs` , `exp` /`exp2`, `log` /`log2`. `lake exe airlean-bin nancheck`
(`lean/AIRLean/Nan/Birth.lean`) reports `SUSPECT` `precision-loss` where an op loses `>= k` significand bits (`12`
f32, `5` f16, `4` bf16) on `>= 25%` of executions with operands below `k` on at least one, classifying
`cancellation` , `underflow` , `amplification` , or `accumulation` . Never above `SUSPECT` . Missing/stale
`nancheck` or `leaneval` exits `4` .

### Neighbour-fill confirmation

For stage B `DEFINITE` device-buffer `oob-read` /`oob-write` on exact inputs (up to 8 per run),
`lean/ffi/metal_host.m` replays the launch four times without validation with the buffer extended (up to 16 MiB) by
sentinel bytes `A, B, A, B` . Observed reads (outputs differ `A` vs `B` , matching within each pair) or writes
(sentinel overwritten) promote to `CONFIRMED` (`observed = "neighbour-fill"`, preview; stays `DEFINITE` without
`--preview` ).

### SUSPECT auto-triage (`--triage`)

`airlean analyze|check|stream --triage` re-examines stage B `SUSPECT` findings (dismissed items move to
`Analysis.dismissed` with `details["triage"]` ):
1. **Benign races** (same-value writes, identical per-byte last values, test-and-set flag reads; proved in
   `Model/BenignRaces.lean` ) are dismissed by default unless an atomic returned shared-memory data or writers
   exceeded `max_records_per_word` .
2. **Device OOB on exact inputs:** GPU validation matching op, offset, and unambiguous binding promotes to
   `CONFIRMED` ; a clean replay dismisses whole-buffer OOB writes (reads stay `SUSPECT` because validation misses
   some OOB reads).
3. **Unknown-input taint:** before stage B, exact-input launches (snapshot or chained) are selected per signature.

Unresolved `(unsupported)` pipelines and mutated `function-table(table-changed)` launches are not replayed;
`textures-bound(unsupported)` , replayable `raytracing(unsupported)` , complete `function-table(unsupported)` , and
render pipelines still replay via `lean/ffi/metal_host.m` .

### Apple code

Dispatches from `/System/` libraries, `/System/` `caller_image` , or `/System/` `linked_libraries` run stage A and
`--live-validation` only unless `--apple-air` is passed (which prints a local-disassembly notice). All Apple-code
findings cap at `SUSPECT` with `details.apple_code` and `details.apple_tier` (`Verdict/Guards.lean`,
`Native/Pipeline.lean` ).

#### Sentinel guards

For exact-input Apple launches (no GPU pointers, `<= 256 MiB` total bound), `lean/ffi/metal_host.m` runs four
unvalidated replays appending 16 KiB `A, B, A, B` guards to every bound `MTLBuffer` . Guard-observed OOBs emit
`SUSPECT` `sentinel-guard` (dropped if validation already reported the same kind).

### Linked and stitched functions

`MTLLinkedFunctions` , stitched libraries, DAG libraries, visible function tables (`function_tables`), and dynamic
libraries (`MTLCompileOptions.libraries`, `preloadedLibraries` ) are recorded with provenance.
- Stage A rebuilds linked/stitched/DAG/dylib/visible-table pipelines in `lean/ffi/metal_host.m` , skipping
  nondeterminism repeats.
- Stage B joins AIR via `Native/MetalToolchain.lean` (`xcrun metal-link`), devirtualizes visible tables into
  direct-call switches (`IR/Devirt.lean`, reporting unset/OOB slots as `DEFINITE` `null-access` ), resolves
  `[[visible]]` function pointers (`airlean.indirect_call`) by matching signature/arity, and demotes mutated tables
  (`table_changed`) to `SUSPECT` . Unlinked external calls or DAG libraries stop the run. Findings carry
  `details.via = "linked-pipeline"` (preview) and bypass the result cache.

### Live validation

`airlean check --live-validation` re-runs the program under Metal shader and API validation (no snapshots) to cover
MPS/MPSGraph/Core ML pipelines that stage A cannot replay. Because validation zeroes invalid loads and drops
invalid stores, only the first report (`order = 0`), non-Apple OOB with unique code across both runs, becomes
`CONFIRMED` (`live-validation`, preview); later reports stay `SUSPECT` . Binary-archive kernels note unknown
validation coverage. Curated API-layer stderr messages become `api-validation` findings.

### Known-bug labels

`knownBugs` in `lean/AIRLean/Verdict/Guards.lean` (plus local `known_bugs.json` ) annotates findings by
`(kind, kernel glob, details, owner version)` with `details.known_bugs` and a `known bug:` line without hiding
findings or changing tiers. Documented library races (PyTorch non-accumulating `index_put_` , `scatter_` ,
`index_copy_` ) print `documented behaviour:` and call-change advice while keeping their tier. Version checks use
OSV-style `fixed` or `last_affected` (next patch for MLX, next minor for PyTorch; macOS version for Apple compiler
entries); user and Apple kernels never match third-party library entries.

### Grouping

Text and `--report` outputs collapse findings of one `(tier, kind)` into one entry (`lean/Cmd/ReportCmd.lean`)
using the first matching anchor (`--json` keeps all findings with group numbers; tiers never change):

| Anchor | Scope | Root cause |
|---|---|---|
| Buffer | `dispatch-race` on one `MTLBuffer` in one process | Missing ordering around that buffer |
| Other access | `race` in one kernel/code with the same partner line (different from own line) | Missing barrier before that access |
| Witness threads | Same witness thread pair in one launch/kernel/code | Single divergence or access pattern |
| Family | `SUSPECT` (no witness thread pair) sharing `(kind, owner, rule, kernel family)` | Per-specialization noise |
| Place | `CONFIRMED`/`DEFINITE` in one kernel/code at the same source/AIR line | Same bug across launches |

### Witness certificates (`--witness DIR`, `airlean verify`)

`--witness DIR` writes one JSON certificate (`airlean-witness` v2,
[lean/AIRLean/Rec/Cert.lean](../lean/AIRLean/Rec/Cert.lean) ) per `DEFINITE` (or `CONFIRMED` from `DEFINITE` )
finding from `sem` , `tensor-op` , `hazard-sem` , `api-residency` , and `launch` . Each certificate records launch
identity and hashes, AIR path/SHA-256, per-binding byte hashes and provenance (`snapshot`, `chained` , `window` ,
`unknown` ), witness threads/fills/schedule, checked fact fields, `bitcode_sha256` , and `finding.trust`
(`Rec/DeciderCert.lean` and `Cmd/AirCheck.lean` also support decider certificates for `fuzzcheck` , `observed` ,
`apicheck` , `hazardcheck` , and `overflowcheck` ; v1 certificates remain readable).

`airlean verify CERT.json ...` runs `lake exe airlean-bin airlean-check` independently, re-reading the recording
(`lean/AIRLean/Rec/`), checking launch fields, witness bounds, input/AIR SHA-256 hashes (chained stage A bytes are
absent -> `cannot check` ), and replaying the witness threadgroups under every fill.

| Verdict | Exit | Meaning |
|---|---|---|
| `verified` | `0` | All checks and replay passed |
| `refuted` | `1` | Fact or replay failed (AIRLean bug or multi-TG dependency) |
| `cannot check` | `3` | Recording/inputs/AIR mismatch, chained bytes, unmodelled construct, or replay limit |

Missing/stale Lean binary exits `4` .

### Fuzzer CONFIRMED conditions

All four must hold (decided by `verdictcheck` `observed` `fuzz` and `lake exe airlean-bin fuzzcheck` ,
`lean/AIRLean/Fuzz/Check.lean` ):
1. Error `>= 10x` the proved tolerance bound `B` , or a special value, index, or exact value differs
   ([Tolerances](#tolerances-of-the-numeric-oracles)).
2. Reproduces `3/3` (`reps == 3`) before and after minimization.
3. Same library's CPU backend passes on the same dtype (`cpu32` must not show the same `special` mismatch for `f16`
   /`bf16`; half-precision arbitration allows `cpu32` when `triage.cpu_half_accumulates` on `Case.exact_ref` ).
4. Standalone repro script reproduces in a fresh process.

GPU/CPU agreements differing only from reference are dropped as conventions; undocumented tie-breaking and
all-masked-row conventions never become `CONFIRMED` . Boundary row-replication (`--oracle boundary`,
`boundary-rows` ) requires wrong replicated rows (or internal error), clean largest smaller count, clean CPU at the
same count, and matching first wrong row in a fresh process (documented rejections/OOM are `rejected-at-limit` ).

### Tolerances of the numeric oracles

| Assumption | Details | Lean modules |
|---|---|---|
| Input-dtype rounding & FTZ | Float64 ref uses input-dtype-rounded values; FTZ input variant and smallest-normal slack accepted (`fp32_ftz: true` M1–M5 Pro, `false` M6) | `Fuzz/Check.lean`, `Verdict/HwProfiles.lean` |
| Universal error bounds | Proved bound `B` allows any summation order and any accumulator `>=` input dtype (`u`), e.g. `(n+2) u sum\|x\|`, 16 ulp for math ops | `Fuzz/Bounds.lean`, `Cmd/FuzzCheck.lean` |
| Default precision | Assumes `MLX_ENABLE_TF32`, `PYTORCH_MPS_FAST_MATH`, `TORCH_ALLOW_TF32_CUBLAS_OVERRIDE` unset | `Fuzz/Check.lean` |
| `10x` margin | Value candidate requires `\|got - ref\| / B >= 10` (`MARGIN`); specials, indices, integers, unwritten outputs compared exact | `Fuzz/Check.lean`, `Cmd/FuzzCheck.lean` |
| Half-precision vacuity thresholds | `10x` bound reaches `1.0` at f16/bf16 sizes: `sum`/`mean`/`cumsum`/`matmul` `n >= 203 / 24`, `softmax` `185 / 6`, `rms_norm` `396 / 38`, SDPA `189 / 10` (f32 needs `n >= 1,677,720`). Covered by metamorphic and exact designs | `Fuzz/Bounds.lean`, `Fuzz/Check.lean` |
| Exact integer designs | Small integers whose partial sums fit input significand in any order (`sum`, `cumsum`, `matmul`, `addmm` with `alpha, beta in {0, +-2^k}`) compare bit-for-bit (`exact_ref`) | `Fuzz/Check.lean`, `Verdict/Observed.lean` |
| Structural special values | NaN, `+-inf`, `-0`, subnormals at boundary/SIMD/tile/middle positions checked against documented conventions (`unchecked` when library-varying) | `Fuzz/SpecialVal.lean`, `Cmd/FuzzCheck.lean` |
| Determinism | 3x GPU bitwise repeat (excluding NaN payloads and float-atomic ops) gives `SUSPECT` `nondeterminism` only | `Verdict/StageA.lean` |
| Float64 + CPU gate | Ops without standalone metamorphic oracles require CPU to pass the same bound (`FuzzGate.cpuOk`) | `Verdict/Observed.lean`, `Cmd/FuzzCheck.lean` |
| Stage D (GPU vs Lean) | Exact bytes compare bit-for-bit; approx bytes use `max(16 * MC spread over 3 runs, 8 ulp, 2^-6 rel)` (`SUSPECT`) | `Native/Pipeline.lean`, `Cmd/NativeChecks.lean` |
| ggml audit | Uses llama.cpp `test-backend-ops` NMSE thresholds (`5e-4` matmul/copy/conv, `1e-7` default) | `Verdict/Observed.lean` |

### False-positive reports

Any non-bug `CONFIRMED` or `DEFINITE` finding takes top priority (use the `false-positive` issue template; target
acknowledgement within 7 days):
1. **Demote within the release:** if no fix is ready in 14 days, return the kind or producer to `previewTable` in a
   patch release (never filter by kernel or library).
2. **Fix the root cause** in the Lean evaluator or tiering rules.
3. **Lock as regression:** add a row in [bugs.md](bugs.md) section C (and a general rule above if applicable) plus
   tests in `tests/test_airlean.py` and `lean/CmdTest/NativeSuite*.lean` . Re-graduation follows
   [Preview gate](#preview-gate) .

Never attach raw recordings ([SECURITY.md](../.github/SECURITY.md#threat-model)). Generate a redacted bundle with
`airlean report-fp REC.jsonl --fingerprint ID` (or `--seq N` , `--archive` ) and review `bundle/buffers/` before
attaching. Unreproducible reports get `needs-repro` .

### Confirming a new finding

1. **User-level repro:** confirm a public-API symptom (wrong values, neighbour overwrite, nondeterminism, slowdown)
   in a fresh process, or mark as "silent" if certain UB has no symptom.
2. **Latest release:** test the same repro against the latest release in a clean venv.
3. **Fixed-kernel check:** re-run `airlean check` or replay with the upstream fix and verify the finding disappears
   (note if kernel signature changed).
4. **Upstream search:** verify against existing issues and PRs.
5. **Root cause:** match recorded arguments to kernel source.
6. **Publish:** keep private drafts in `AIRLEAN_PRIVATE_BUGS` until public upstream
   ([CONTRIBUTING.md](../.github/CONTRIBUTING.md#publishing-a-bug)), then add to [bugs.md](bugs.md) and regression
   tests in `tests/test_airlean.py` / `lean/CmdTest/NativeSuite*.lean` .
