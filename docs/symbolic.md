# Symbolic execution (stage C, `airlean.symb`)

Stage B (the Lean finder) runs a recorded launch concretely, but it may not run every
threadgroup: a launch of more than 64 threadgroups gets a **sample** (corners, shape
boundaries, a few random ones) under `--threadgroups auto`, the default for library kernels,
and any launch can be cut by the time limit ([usage.md](usage.md#time-controls)). It also checks
only the **recorded sizes**. A bug that only a middle threadgroup or a few threads hit, or that
needs a different size, can be missed.

Stage C closes both gaps. It runs the kernel once for a *symbolic* thread, so every thread of
every threadgroup is covered at once, and it can make host parameters symbolic under a host
contract (size mode). A symbolic hit becomes a **DEFINITE** finding only after stage B's finder
has reproduced it on the witness threadgroup and Lean has proved that, at that thread, the fault
happens for every value of the data the search does not know ([Queries for Lean](#queries-for-lean)).
Everything else stays SUSPECT.

**Where it runs.** Lean searches, confirms and proves: `lake exe leaneval --symb`
(`lean/AIRLean/Symb/`: `Term.lean` the terms, `Enum.lean` the solver, `SVal.lean`,
`Engine.lean`, `Intr.lean`, `Exec.lean` the executor, `Search.lean` the check, its confirmation
and proofs, `Sizes.lean` size mode). `airlean/symb/check.py` writes the launch directory, as for
stage B, and turns the answer into findings. `tests/symb_ref/` is a Python reference engine that
the Lean engine is tested against (`tests/test_symb_reference.py`; affine loop summarization is
Lean-only, while the Python reference stops at the loop unroll bound); names below such as
`Engine.query` or `WALL_CAP` are those of both.

**Requirements.** No z3: the terms, the enumeration and the search are AIRLean's own. Stage C
needs a current `leaneval` and a CaDiCaL binary (bundled in the macOS arm64 wheel, `elan which
cadical` in `lean/`, or `cadical` on `PATH`); `--symbolic` checks for them before any work and
stops with exit 4 without them, and the API raises `ToolError`. The Python terms
(`airlean/symb/bv.py`) are used to write size-mode contracts.

- [Use](#use) and [Verdicts](#verdicts)
- [What is checked](#what-is-checked) and [Model](#model)
- [Confirmation](#confirmation) and [Evaluation](#evaluation)
- [Integration into the pipeline](#integration-into-the-pipeline) and [Queries for Lean](#queries-for-lean)
- [Limitations](#limitations)

## Use

`--symbolic` (of `airlean check`, `analyze` and the other analysing commands) runs stage C on every launch whose
threadgroups stage B did not all run: a sampled grid, or one cut by the time limit. The API:

```python
from airlean.symb import check_all_threads, check_symbolic_sizes, symbolic_stage

r = check_all_threads(ll_path, dispatch, budget_s=30, unroll=64)
r.verdict    # 'violation-confirmed' | 'safe-for-this-launch' | 'incomplete'
r.findings   # DEFINITE (reproduced by the finder, proved by Lean) and SUSPECT
             # (with details['reason'])
r.stats      # paths, solver queries, incomplete_reasons, candidates, elapsed_s ...

r = check_symbolic_sizes(ll_path, dispatch,
        sym={"n": ("bytes", 5, 0, 32),          # setBytes(5), byte offset 0, uint32
             "T": ("tptg", 0),                  # threads_per_threadgroup.x
             "G": ("grid", 0),                  # Dispatch.grid.x
             "lx": ("buffer_length", 0)},       # BufferBinding(0).length in bytes (also ("tgmem", i))
        pre=lambda V: bv.And(bv.ULE(V["n"], 6656), V["lx"] == 2 * V["n"], ...))

findings = symbolic_stage(dispatches, index=None, budget_s=30)   # pipeline stage
```

`bv` is `airlean.symb.bv`; its builders follow z3's Python API (`And`, `ULE`, `If`, `Extract`,
...). Every symbolic variable is a 64-bit bit-vector, so the contract can do host arithmetic
without overflow worries. A setBytes field is the low `bits` bits of its variable. `pre` may
introduce extra free variables, such as a row count.

## Verdicts

| verdict | meaning |
|---|---|
| `violation-confirmed` | at least one DEFINITE finding: a concrete witness (threadgroup, thread, and in size mode a concrete launch) on which stage B's finder, run on that threadgroup alone, reports a DEFINITE finding of the same kind at the same IR line, and Lean's check of the fault query holds |
| `safe-for-this-launch` | every path was explored, every check was proven unsatisfiable, and no construct was skipped. In size mode this covers every parameter value that satisfies `pre` |
| `incomplete` | anything else: work or path budget, the wall-clock cap, the loop unroll bound, solver `unknown`, an unsupported construct, or symbolic hits that could not be confirmed. This verdict never claims safety |

## What is checked

The properties match stage B's finding kinds, so that confirmation can match on kind and line:

* **oob-read / oob-write**: every load, store, atomic, memset/memcpy and `simdgroup_matrix`
  load/store. Device buffers are modelled as in stage B, as the whole MTLBuffer. setBytes,
  globals, threadgroup memory and thread allocas are checked too.
* **int-overflow**: poison from `nsw`/`nuw`/`exact` (also on `i1`), from a shift by at least the
  bit width, from `fptosi`/`fptoui` out of range, from `llvm.abs(INT_MIN)` (also in a vector
  lane), or from `llvm.ctlz`/`cttz(0, true)`, when it reaches a memory address, a branch or
  switch condition, a divisor, or a `memset`/`memcpy`/`memmove` length. It is
  reported at the line that produced the poison. Poison that is only stored as data is not
  reported (stage B treats it as SUSPECT).
* **div-by-zero**, including `INT_MIN / -1`.
* **undef-use**: executing `unreachable`.

## Model

* **Thread.** `thread_position_in_threadgroup` and `threadgroup_position_in_grid` are
  bit-vector variables bounded by the launch. For `dispatchThreads` launches the edge
  threadgroups are partial: `threads_per_threadgroup = min(T, G - tg*T)`. All derived builtins
  (SIMD lane, SIMD group, quad, grid position, ...) are expressions over these variables.
  Scalar arguments stay concrete.
* **Values.** Integers use the IR's bit widths (SMT-LIB QF_BV semantics; `i1` is a 1-bit
  vector), so wrapping and overflow are exact. Every symbolic integer also carries an unsigned
  interval, which decides most comparisons and bounds checks without the solver. Floats are
  computed concretely with Lean's evaluator when all inputs are concrete and the value is the
  GPU's; otherwise they are *unknown*, and comparisons of unknown floats become fresh Booleans.
  Values the GPU computes only approximately are unknown: `exp`, `sin`, `pow` and the other
  approximate functions, fast-math `sqrt` and division, an add the back end fuses with a
  multiply, and the operand-dependent cases of exact functions (a NaN, an fp32 denormal with
  flushing, a tie between +0 and -0).
* **Memory.** A load reads the recorded bytes when the snapshot is valid, no writable view of the
  same MTLBuffer exists in the launch, and the address is concrete or has at most 64 aligned
  candidates (an `ite` over them). A symbolic-address read of a whole valid read-only buffer,
  aligned to its size, is a fresh value bounded by the buffer's min/max. Any other load returns
  a fresh value marked *data-dependent*. Threadgroup memory always reads fresh, because other
  threads write it. Thread allocas are precise per path.
* **Control flow.** Execution is path-sensitive and depth-first over the CFG, with phi nodes and
  inlined calls. A branch is split only when both sides are satisfiable. **Non-loop-exit symbolic
  branches** (and data-dependent branches even at loop exits) are not forked when their region
  allows it: the region up to the immediate post-dominator is explored for both sides and merged
  into one state (phis and alloca cells become `ite` over the sub-path guards), which avoids
  exponential path growth in argmax, sorting networks and similar code. A region with a loop, a
  call to a defined function, a memory intrinsic, an atomic, a barrier, a new alloca or a select
  between two allocations is forked instead.
* **Loops.** Loops are unrolled while the exit condition is concrete. In Lean (`Symb/Exec.lean`),
  once a loop exceeds `unroll` iterations (with `unroll >= 64`), `trySummarizeAffineLoop`
  attempts sound affine loop summarization on canonical counted loops (single-block rotated or
  two-block header-tested), checking all remaining iterations symbolically in one pass and
  advancing to the exit without marking `incomplete`. Loops that cannot be summarized (and any
  loop hitting `unroll` in the Python reference `tests/symb_ref/`) follow only the exit and mark
  the verdict `incomplete` (`"loop unroll bound reached"`).
* **Intrinsics.** Modelled symbolically (`Symb/Intr.lean`): integer min/max/clamp/abs/mul_hi,
  `max3`/`min3`/`median3`/`abs_diff`/`any`/`all`, saturating and halving arithmetic (`add_sat`,
  `sub_sat`, `hadd`, `rhadd`, `llvm.{s,u}{add,sub}.sat`, `llvm.{s,u}{add,sub,mul}.with.overflow`),
  bit-manipulation ops (`rotate`, `air.popcount`/`clz`/`ctz`/`reverse_bits`/`extract_bits`/
  `insert_bits`, `llvm.ctpop`/`ctlz`/`cttz`/`bitreverse`/`bswap`/`fshl`/`fshr`), 24-bit
  multiply-add (`mul24`, `mad24`), conversions (including saturating ones), `llvm.smax`/`umin`/`abs`,
  and the memory intrinsics. `air.mad_sat` and exact float math are computed when their inputs are
  concrete, unknown otherwise. Barriers are no-ops.
  SIMD/quad collectives and `simdgroup_matrix` multiplies return fresh data-dependent values;
  `simdgroup_matrix` load/store check the two elements each lane touches. `air.sincos` and
  `air.frexp` are checked writes of an unknown value through their pointer. An unknown intrinsic
  without pointer arguments, or a float one that takes texture handles or device pointers,
  returns a fresh value; any other unknown intrinsic with a pointer argument ends the path
  (`incomplete`).
* **Solver** (`Symb/Enum.lean`). A query is the path condition and one more condition. Most
  queries are decided by **enumeration**: each level of the path condition keeps, as columns,
  the rows of input values that satisfy it, and a query filters them. An input ranges, per row,
  over what its conjuncts `v == e`, `v <= e`, `v < e` allow once `e` is known (else over its
  whole domain), so a size an equation defines adds one value per row. This is exact while a
  join evaluates at most `ENUM_LIMIT` rows times term nodes and keeps at most `ROWS_CAP` bytes
  of rows. The rest go to symbcheck's solver in the same process (`Symb/Solve.lean`): Lean
  bit-blasts the conjunction, CaDiCaL solves it under a conflict limit (50,000; twice that in
  size mode), an unsatisfiable answer counts only when Lean's verified LRAT checker accepts the
  proof, and a model is evaluated against the query before it is used. The term builder
  (`Term.lean`) computes an operation on zero-extended values at the width its result needs and
  turns division by a power of two into a shift (`Symb/Narrow.lean` proves each rewrite).
  symbcheck adds, for each quotient `x * y / m` of a product no wider than it, the proved fact
  that `x < m` and `0 < y` give `x * y / m < y`, together with ceil-division bounds
  `(x * y + m - 1) / m <= y` and `tg * m < a` when `tg < (a + m - 1) / m`
  (`Symb/DivFact.lean`: `addFact_sound`, `addCeilFact_sound`, `addCeilMulFact_sound`); it bounds
  indexes such as `gid * n / m`, which CaDiCaL does not find through multiplier and divider
  circuits.
* **Budget.** Work is counted in estimated nanoseconds of CPU (enumerated rows times nodes; per
  solver query a fixed cost plus a cost per clause of its CNF, and the conflicts of an `unknown`
  one), not seconds, so answers do not depend on machine load. The budget (`budget_s`) counts
  10^9 per second (`WORK_PER_S`) and each interpreted instruction `STEP_WORK`. The wall clock
  only stops a run at `WALL_CAP` (4) times the budget, a safety cap that makes the verdict
  `incomplete` and never changes a decided answer. Each check numbers its terms and fresh
  variables from 0, so its answers do not depend on the kernels checked before it. A conflict
  limit hit is `unknown` (`solver-unknown`), and the check is `incomplete`: typically nonlinear
  arithmetic over two wide sizes that the quotient fact does not cover.

## Confirmation

For each `(kind, line)` with a satisfiable check, the search's model gives a witness threadgroup
and thread, and stage B's finder (`leaneval`'s `finder`, in the same process) runs that
threadgroup alone. The finding can be DEFINITE only if that run reports the same kind at the
same line as DEFINITE, and only then is the fault query sent to Lean ([below](#queries-for-lean)).
The reported finding is the finder's own, with `details["source"] = "symb"`, `witness_tg`,
`witness_lid`, the symbolic condition and `in_concrete_sample` (whether the default sampler would
have run that threadgroup).

If the first model fails, more models with other threadgroups are tried: up to 3 models for each
of the (at most 4) paths that reached the check. A `(kind, line)` still unconfirmed becomes
SUSPECT, with the reason: the concrete run did not reproduce it, reported it only as SUSPECT, or
the witness depends on unknown data.

**Size mode.** The model is first turned into a concrete launch: the setBytes fields, grid and
threadgroup size are patched and the buffers resized, their contents the recorded bytes repeated
and marked valid. Small sizes are preferred (1 MiB, 64 MiB, 1 GiB caps). A witness whose path
depends on buffer contents is never DEFINITE in size mode, because the data was synthesised.
Size mode splits on the feasible threadgroup sizes (at most 256 of them, otherwise it does not
split), which keeps `tg * T + lid` linear. Before that it narrows the 64-bit host values: upper
bounds are read off `pre` (`n <= 6656`, `lx == 2*rows*n`, ...; `contractBounds` in
`Symb/Sizes.lean`, `contract_bounds` in `tests/symb_ref/check.py`), all bounds are proved together
under `pre` with one checked proof, and each value below `2^k` becomes a `k`-bit input,
zero-extended (`narrowed`). If that proof fails, every value stays 64-bit.

## Evaluation

`python -m airlean.symb.evaluate known|fp|sizes` reruns the evaluation (`airlean/symb/evaluate.py`;
it needs the MLX recordings it names, and `known`/`sizes` also MLX HEAD's AIR in
`out/cache/air/mlx-head/ll`, falling back to legacy `out/air/mlx-head/ll`).
Run times depend on the machine and its load and are not quoted here.

**Known bugs, all-threads mode, recorded launches** (`known`). "Buggy" is the AIR of the shipped
`mlx.metallib`; "fixed" is MLX HEAD.

| bug | buggy | fixed |
|---|---|---|
| FFT #4740 (rader 256, 1 tg; 2 launches) | violation-confirmed: oob-read + oob-write | safe |
| strided scan #4430 (128 and 8192 tgs) | violation-confirmed: 2 oob-read + 2 oob-write; some witness threadgroups are **not in the concrete sample** | not comparable: the HEAD kernel takes an extra buffer the recorded launch does not bind |
| conv1d #4750 (6 tgs; 2 launches) | violation-confirmed: oob-read | safe |
| conv2d #4653 (151 tgs; 2 launches) | violation-confirmed: oob-read; the witness threadgroup is **not in the concrete sample** | safe for all 151 tgs |
| layer_norm #4772 (4 tgs; 3 launches) | violation-confirmed: oob-write (thread-local `float[8]`, negative offset) | safe |

**Size mode** (`sizes`; kernels of `tests/kernels/symb_overflow.metal` and MLX layer_norm).

| kernel | host contract | result |
|---|---|---|
| `resample_u32`: `int(gid * in_len) / int(out_len)`, 32-bit | `1 <= in_len, out_len <= 2^20`, grid = out_len, buffer lengths = 4 * len | violation-confirmed (e.g. in_len = out_len = 262143: negative read offset) |
| `resample_i32`: `int * int` (nsw) | same | violation-confirmed: int-overflow at the multiply, used as an address |
| `resample_u64`: fixed, 64-bit index | same | **safe for all sizes**: `gid * in_len / out_len < in_len` follows from `gid < out_len` through the quotient fact |
| MLX layer_norm, shipped | `1 <= n <= 6656`, `T = 32*ceil(ceil(n/8)/32)`, grid = rows*T with rows in 1..4, lengths 2*rows*n (x, out) and 2*n (w, b) | violation-confirmed over all 26 threadgroup sizes; witness n 1, T 32, thread 1: `float[8]` write at a negative offset |
| MLX layer_norm, HEAD | same | **safe for every n in 1..6656**, all 26 threadgroup sizes |

**False-positive check** (`fp`): clean recorded launches of the MLX test suite, deduplicated by
kernel and launch signature, at most 2 per kernel; `--big` takes only launches with more than 64
threadgroups. Any DEFINITE finding is cross-checked with a full concrete run and the GPU under
shader validation. The expected result is no DEFINITE finding; launches the budget does not
finish are `incomplete`.

## Integration into the pipeline

`symbolic_stage(dispatches, index, budget_s=30)` checks each distinct launch
(`pipeline.launch_signature`, resolving AIR via `linked_ll_for_dispatch` so linked/visible
functions and dynamic libraries are included). With `--symbolic` it runs in the stage B worker, after stage B's
run, on every launch whose threadgroups stage B did not all run; it receives the inputs stage A
reconstructed, so more snapshots are valid and more addresses resolve to recorded data. Its
findings carry `details["source"] == "symb"` and `details["symb_verdict"]` (the launch's verdict);
DEFINITE ones carry `details["symbcheck"]` (Lean's answer): Lean is the only decider of a stage C
DEFINITE. `symb` findings merge with stage B's findings of the same kind, kernel and line. A failure of the
stage, or a missing or stale `leaneval`, is a tool failure (exit 4).

## Queries for Lean

Stage C checks each reproduced candidate via `checkAir` (one solver query) or the `checkFault`
fallback (`faultQuery` in `Symb/Search.lean`: two queries — validity of the implication plus
satisfiability of the witness hypotheses): the launch's constraints with the witness thread (and
size values) fixed, and not the candidate's path and fault condition.
- `valid` (unsatisfiable, with a proof Lean's LRAT checker accepts) makes the finding DEFINITE.
- `invalid` keeps it SUSPECT: the fault depends on data the search does not know, and the
  finder's reproduction used one value of it (a misaligned load, for one).
- `unknown` keeps it SUSPECT.
- A model that does not satisfy the query is a tool bug (status `error`, exit 4).

When it can, Lean builds the formula itself from the AIR (`checkAir`, as `symbcheck --air`
does): it runs the witness thread with its own evaluator on symbolic integers for the unknown
bytes, and `AIRLean.Symb.SymEval.concrete_sound_of_check` says a valid formula means the thread
faults for every value of them. Lean refuting a claim whose query the search proved is a tool
bug; the reverse is not, since Lean's evaluator reads bytes the search treats as unknown.
`details.symbcheck_path` is `air` (supporting `oob-read`, `oob-write`, `div-by-zero`, and
`int-overflow`), or `to_query` when the evaluator does not support the kernel or the finding
kind (`undef-use`): then the formula is translated from the search's terms (`Tab.query`), and
that translation is not proved. [lean.md](lean.md) ("Bit-vector validity with a checked proof")
has the theorems.

`AIRLEAN_SYMB_DUMP=DIR` writes every query of `Engine.query` to `DIR` as a symbcheck input file
(`.q`) whose first line is the search's answer and time; `lake exe symbcheck` decides such files.

## Limitations

* One launch per call. Cross-threadgroup races and barrier divergence are left to stage B.
  Barriers are no-ops for the per-thread address analysis, and values written by other threads
  (threadgroup memory, device buffers the launch writes) are unknown.
* Float values are unknown unless their inputs are concrete, so addresses computed through float
  math, or through data the launch writes, give only SUSPECT hits.
* Accesses are assumed to respect their IR `align` (misaligned accesses are not checked here).
  Inbounds-GEP poison is not checked (stage B reports it as SUSPECT).
* Large kernels (sorting networks, quantized GEMMs) can exceed the default 30 s budget. They end
  `incomplete`, never `safe`.
* Textures and Metal 4 tensor ops are unsupported: texture reads return unknown values, texture
  writes and tensor ops end the path. Function pointers and indirect calls end the path too;
  such launches are `incomplete`.
