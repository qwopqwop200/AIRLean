# Static and formal analyses

Beyond concrete GPU replay (stage A) and stage B's Lean AIR evaluator, AIRLean provides two
solver-backed formal analyses — symbolic all-threads execution (`--symbolic`, stage C) and
specification proving (`airlean prove`) — the
[static 32-bit address-overflow audit](#static-32-bit-address-overflow-analysis-airleanchecksoverflow),
and the [Wave 1–9 compiled Lean formal & static analyses](#wave-19-formal-and-static-analyses-airlean-bin-wavecheck)
(`metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`,
`check-batch-invariant`, cross-chip portability, ABI layout, and `verify-opt` extensions).

## Symbolic execution (stage C, `airlean.symb`)

Stage B (the Lean finder) runs a recorded launch concretely, but it may not run every
threadgroup: a launch of more than 64 threadgroups gets a **sample** (corners, shape
boundaries, a few random ones) under `--threadgroups auto`, the default for library kernels,
and any launch can be cut by the time limit ([usage.md](usage.md#time-controls)). It also checks
only the **recorded sizes**. A bug that only a middle threadgroup or a few threads hit, or that
needs a different size, can be missed.

Stage C addresses both gaps. It executes the kernel symbolically over thread and threadgroup
indices, covering all threads of the grid in one run when exploration finishes within budget,
and it can make host parameters symbolic under a host
contract (size mode). A symbolic hit becomes a **DEFINITE** finding only after stage B's finder
has reproduced it on the witness threadgroup and Lean has proved that, at that thread, the fault
happens for every value of the data the search does not know ([Queries for Lean](#queries-for-lean)).
Everything else stays SUSPECT.

**Where it runs.** Lean searches, confirms and proves: `lake exe airlean-bin leaneval --symb`
(or `lean/.lake/build/bin/leaneval --symb`; `lean/AIRLean/Symb/`: `Term.lean` the terms, `Enum.lean` the solver, `SVal.lean`,
`Engine.lean`, `Intr.lean`, `Exec.lean` the executor, `Search.lean` the check, its confirmation
and proofs, `Sizes.lean` size mode, `TabSound.lean` term-table/SVal/`AMem.cut`/`undef-use`
soundness proofs, and `SymEvalProof.lean` `SymEval` soundness proofs). `airlean/symb/check.py` writes the launch directory, as for
stage B, and turns the answer into findings. `tests/symb_ref/` is a Python reference engine that
the Lean engine is tested against (`tests/symb/test_symb_reference.py`; affine loop summarization is
Lean-only, while the Python reference stops at the loop unroll bound); names below such as
`Engine.query` or `WALL_CAP` are those of both.

**Requirements.** No z3: the terms, the enumeration and the search are AIRLean's own. Stage C
needs a current `leaneval` and a CaDiCaL binary (bundled in the macOS arm64 wheel, `AIRLEAN_CADICAL`,
the elan toolchain in `lean/lean-toolchain` / `elan which cadical`, or `cadical` on `PATH`); `--symbolic` checks for them before any work and
stops with exit 4 without them, and the API raises `ToolError`. The Python terms
(`airlean/symb/bv.py`) are used to write size-mode contracts.

- [Use](#use) and [Verdicts](#verdicts)
- [What is checked](#what-is-checked) and [Model](#model)
- [Confirmation](#confirmation) and [Evaluation](#evaluation)
- [Integration into the pipeline](#integration-into-the-pipeline) and [Queries for Lean](#queries-for-lean)
- [Limitations](#limitations)

### Use

`--symbolic` (supported on `airlean analyze`, `check`, `stream`, `dev suite analyze`, and `dev fuzzsan`; not `airlean kernel`) runs stage C on every launch whose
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

### Verdicts

| verdict | meaning |
|---|---|
| `violation-confirmed` | at least one DEFINITE finding: a concrete witness (threadgroup, thread, and in size mode a concrete launch) on which stage B's finder, run on that threadgroup alone, reports a DEFINITE finding of the same kind at the same IR line, and Lean's check of the fault query holds |
| `safe-for-this-launch` | every path was explored, every check was proven unsatisfiable, and no construct was skipped. In size mode this covers every parameter value that satisfies `pre` |
| `incomplete` | anything else: work or path budget, the wall-clock cap, the loop unroll bound, solver `unknown`, an unsupported construct, or symbolic hits that could not be confirmed. This verdict never claims safety |

### What is checked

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

### Model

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
  of rows. The rest go to the in-process solver (`Symb/Solve.lean`, shared with `symbcheck`): by
  default (`plain = false`), `optProg` simplifies (`simpProg`), prunes via cone of influence
  (`Prove.prune`), adds division facts (`withDivFacts`), and simplifies again — short-circuiting to
  `valid` without invoking CaDiCaL when the goal simplifies to constant `1` (`Prog.holds_of_opt_imm`).
  Otherwise Lean bit-blasts the conjunction, CaDiCaL solves it under a conflict limit (50,000; twice
  that in size mode), an unsatisfiable answer counts only when Lean's verified LRAT checker accepts the
  proof, and a model is evaluated against the query before it is used. The term builder
  (`Term.lean`) computes an operation on zero-extended values at the width its result needs and
  turns division by a power of two into a shift (`Symb/Narrow.lean` proves each rewrite).
  The solver (`Symb/DivFact.lean`) adds, for each quotient `x * y / m` of a product no wider than it, the proved fact
  that `x < m` and `0 < y` give `x * y / m < y`, together with ceil-division bounds
  `(x * y + m - 1) / m <= y` (requiring `x <= m` and `0 < m`) and `tg * m < a` when
  `tg < (a + m - 1) / m` (requiring `0 < m`)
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

### Confirmation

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
and marked valid. Small sizes are preferred (1 MiB, 64 MiB, 1 GiB caps; Lean confirmation `REPLAY_LIMIT` allows up to 1 GiB, while Python `airlean.symb.check.concretize()` enforces a 256 MiB cap). A witness whose path
depends on buffer contents is never DEFINITE in size mode, because the data was synthesised.
Size mode splits on the feasible threadgroup sizes (at most 256 of them, otherwise it does not
split), which keeps `tg * T + lid` linear. Before that it narrows the 64-bit host values: upper
bounds are read off `pre` (`n <= 6656`, `lx == 2*rows*n`, ...; `contractBounds` in
`Symb/Sizes.lean`, `contract_bounds` in `tests/symb_ref/check.py`), all bounds are proved together
under `pre` with one checked proof, and each value below `2^k` becomes a `k`-bit input,
zero-extended (`narrowed`). If that proof fails, every value stays 64-bit.

### Evaluation

The historical evaluation results below were collected against MLX's shipped `mlx.metallib`
and MLX HEAD's AIR (local cache, not committed).
Run times depend on the machine and its load and are not quoted here.

**Known bugs, all-threads mode, recorded launches.** "Buggy" is the AIR of the shipped
`mlx.metallib`; "fixed" is MLX HEAD.

| bug | buggy | fixed |
|---|---|---|
| FFT #4740 (rader 256, 1 tg; 2 launches) | violation-confirmed: oob-read + oob-write | safe |
| strided scan #4430 (128 and 8192 tgs) | violation-confirmed: 2 oob-read + 2 oob-write; some witness threadgroups are **not in the concrete sample** | not comparable: the HEAD kernel takes an extra buffer the recorded launch does not bind |
| conv1d #4750 (6 tgs; 2 launches) | violation-confirmed: oob-read | safe |
| conv2d #4653 (151 tgs; 2 launches) | violation-confirmed: oob-read; the witness threadgroup is **not in the concrete sample** | safe for all 151 tgs |
| layer_norm #4772 (4 tgs; 3 launches) | violation-confirmed: oob-write (thread-local `float[8]`, negative offset) | safe |

**Size mode** (kernels of `tests/kernels/symb_overflow.metal` and MLX layer_norm).

| kernel | host contract | result |
|---|---|---|
| `resample_u32`: `int(gid * in_len) / int(out_len)`, 32-bit | `1 <= in_len, out_len <= 2^20`, grid = out_len, buffer lengths = 4 * len | violation-confirmed (e.g. in_len = out_len = 262143: negative read offset) |
| `resample_i32`: `int * int` (nsw) | same | violation-confirmed: int-overflow at the multiply, used as an address |
| `resample_u64`: fixed, 64-bit index | same | safe for all sizes (under the host contract and stage C model): `gid * in_len / out_len < in_len` follows from `gid < out_len` through the quotient fact |
| MLX layer_norm, shipped | `1 <= n <= 6656`, `T = 32*ceil(ceil(n/8)/32)`, grid = rows*T with rows in 1..4, lengths 2*rows*n (x, out) and 2*n (w, b) | violation-confirmed over all 26 threadgroup sizes; witness n 1, T 32, thread 1: `float[8]` write at a negative offset |
| MLX layer_norm, HEAD | same | safe for every `n` in `1..6656`, all 26 threadgroup sizes (under the host contract and stage C model) |

**False-positive check:** clean recorded launches of the MLX test suite, deduplicated by
kernel and launch signature, at most 2 per kernel (filtering to launches with more than 64
threadgroups when testing large grids). Any DEFINITE finding is cross-checked with a full concrete run and the GPU under
shader validation. The expected result is no DEFINITE finding; launches the budget does not
finish are `incomplete`.

### Integration into the pipeline

`symbolic_stage(dispatches, index, budget_s=30)` checks each distinct launch
(`pipeline.launch_signature`, resolving AIR via `air.link.linked_ll_for_dispatch` so linked/visible
functions and dynamic libraries are included). With `--symbolic` it runs in the stage B worker, after stage B's
run, on every launch where stage B succeeded (not `unsupported` or `error`) without running all
threadgroups (`run < total`), passing `index=None`; it receives the inputs stage A
reconstructed, so more snapshots are valid and more addresses resolve to recorded data.
`symbolic_stage` returns only DEFINITE findings unless called with `include_suspect=True`, so
unconfirmed symbolic SUSPECT hits are omitted from `--symbolic` pipeline output. Its
findings carry `details["source"] == "symb"` and `details["symb_verdict"]` (the launch's verdict);
DEFINITE ones carry `details["symbcheck"]` (Lean's answer): Lean is the only decider of a stage C
DEFINITE. `symb` findings merge with stage B's findings of the same kind, kernel and line. A failure of the
stage, or a missing or stale `leaneval`, is a tool failure (exit 4).

### Queries for Lean

Stage C checks each reproduced candidate via `checkAir` (one solver query, plus a second
consistency query against the search on the `invalid` branch) or the `checkFault`
fallback (using `faultQuery` in `Symb/Search.lean`; `checkFault` runs two queries — validity of
the implication plus satisfiability of the witness hypotheses): the launch's constraints with the
witness thread (and size values) fixed, and not the candidate's path and fault condition.
- `valid` (unsatisfiable, with a proof Lean's LRAT checker accepts, or simplified directly to
  constant true without invoking CaDiCaL, `concrete_sound_of_opt_imm`) on the `checkAir` (`air`) path
  makes the finding DEFINITE; the `checkFault` (`to_query`) fallback — whose `Tab.query` translation
  into `Symb.Formula` is proved in `Symb/TabSound.lean`, while the full Stage C search engine
  (`Symb/Exec.lean` / `Tab.cone`) is not end-to-end proved against the AIR — stays SUSPECT even when `valid`.
- `invalid` keeps it SUSPECT: the fault depends on data the search does not know, and the
  finder's reproduction used one value of it (a misaligned load, for one).
- `unknown` keeps it SUSPECT.
- A model that does not satisfy the query is a tool bug (status `error`, exit 4).

When it can, Lean builds the formula itself from the AIR (`checkAir`, as `symbcheck --air`
does): it runs the witness thread with its own evaluator on symbolic integers for the unknown
bytes, and `AIRLean.Symb.SymEval.concrete_sound_of_check_opt` (and `concrete_sound_of_opt_imm`) says a valid formula means the thread
faults for every value of them. Lean refuting a claim whose query the search proved is a tool
bug; the reverse is not, since Lean's evaluator reads bytes the search treats as unknown.
`details.symbcheck_path` is `air` (supporting `oob-read`, `oob-write`, `div-by-zero`, and
`int-overflow`). When `SymEval.formula` does not support the kernel or finding kind
(e.g. `undef-use`), Stage C falls back to `to_query` (`Tab.query`); although `Symb/TabSound.lean`
proves `Tab.query`'s translation, `undef-use`, `SVal`, `AMem.cut`, and aggregate/vector ops,
`Search.lean` still caps `to_query` to SUSPECT because full search exploration is not end-to-end
proved against the AIR. [lean.md](lean.md) (`Symb/SymEvalProof.lean`, `Symb/TabSound.lean`) has
the theorems.

`AIRLEAN_SYMB_DUMP=DIR` writes every query of `Engine.query` to `DIR` as a symbcheck input file
(`.q`) whose first line is the search's answer and time; `lake exe airlean-bin symbcheck`
(or `lean/.lake/build/bin/symbcheck`) decides such files.

### Limitations

* One launch per call. Cross-threadgroup races and barrier divergence are left to stage B.
  Barriers are no-ops for the per-thread address analysis, and values written by other threads
  (threadgroup memory, device buffers the launch writes) are unknown.
* Float values are unknown unless their inputs are concrete, so addresses computed through float
  math, or through data the launch writes, give only SUSPECT hits.
* Accesses are assumed to respect their IR `align` (misaligned accesses are not checked here).
  Inbounds-GEP poison is not checked (stage B reports it as SUSPECT).
* Large kernels (sorting networks, quantized GEMMs) can exceed the default 30 s budget (120 s in size mode). They end
  `incomplete`, never `safe`.
* Textures and Metal 4 tensor ops are unsupported: texture reads return unknown values, texture
  writes and tensor ops end the path. Function pointers and indirect calls end the path too;
  such launches are `incomplete`.

---

## Prove mode: `airlean prove`

`airlean prove KERNEL.metal SPEC` decides whether one kernel meets a specification you write:
what every element of its output buffers must hold after a launch, for **every** content of its
input buffers and **every** schedule of its threads, in the semantics of AIR that AIRLean's Lean
model defines (`lean/AIRLean/Sem`, [lean.md](lean.md)). The kernel is the AIR Apple's compiler
makes from your source, compiled as `airlean kernel` compiles it (fast math, `mathMode` 2).

```
$ airlean prove examples/prove/reduce.metal examples/prove/reduce.spec
PROVED: reduce_sum (examples/prove/reduce.metal, examples/prove/reduce.spec)
  certificate: checked, not saved (--cert DIR)
  times (ms): check 740, samples 20, sat 2309, symbolic 5
```

The answer is one of:

| Answer | Exit | Meaning |
|---|---|---|
| `PROVED` | 0 | The goal *requires imply obligations and ensures* holds for every input: either it simplified directly to the constant true (`mode: "trivial"`, no solver needed; without `--cert`, prints `certificate: none: the goal is the constant true` or `none: the goal simplified to true`), or CaDiCaL showed its negation unsatisfiable and Lean's verified LRAT checker accepted the proof. Unsatisfiable `require` clauses yield a vacuous proof (still exit 0, with a `WARNING:` line and `vacuous` in JSON). `--cert DIR` saves `DIR/manifest.json` plus, for non-trivial proofs, the CNF and LRAT proof (`DIR/formula.cnf`, `DIR/proof.lrat`, or `DIR/slices/<i>.{cnf,lrat}` with `--slice`); `--check-cert DIR` checks a saved proof instead of solving |
| `REFUTED` | 1 | Inputs that satisfy every `require` on which the Lean semantics faults (an out-of-bounds read, a division by zero, ...) or ends with memory that breaks an `ensure`. The inputs and outputs are printed (truncated to 64 hex chars in text; `--json FILE` has the full buffers). A kernel prove mode cannot evaluate symbolically (see Limits) is still run on the random inputs, so it can be refuted too (`symbolic` in the JSON says why it cannot be proved). With `--gpu` a wrong-result counterexample is replayed on the GPU: `gpu: confirmed` when the GPU returns the same buffers as the Lean semantics |
| `UNKNOWN` | 3 | Not decided: an unsupported construct, a possible race, threads that wait at different barriers, the solver's time limit, or a solver model the concrete semantics does not confirm. Never a guess |
| `PARTIAL` | 3 | Filtered check (`--only PATTERN`): matching obligation/ensure slices passed, but unchecked slices remain, so `PROVED` is never claimed |

Exit 2 is a usage error (a spec that does not parse or type-check, a `.metal` file that does not
compile). Exit 4 is a tool failure: `proveCheck` (`lean/Cmd/ProveCheck.lean`) is not built or is
stale (`airlean setup --lean` builds it; `airlean doctor` lists it), no CaDiCaL binary is found
(wheel-bundled binary, `AIRLEAN_CADICAL`, the elan toolchain / `elan which cadical`, or `cadical` on `PATH`), or `proveCheck`
gave an answer AIRLean cannot read. Compiling a `.metal` file needs the Metal toolchain; an AIR
`.ll` file is read as it is.

| Option | Meaning |
|---|---|
| `--timeout S` | CaDiCaL's time limit in seconds (default 60); reaching it gives `UNKNOWN` |
| `--conflicts N` | CaDiCaL conflict limit per goal/slice (`-c N`) |
| `--only PATTERN` | Check only matching obligation/ensure slices while iterating (repeatable; returns `PARTIAL`, exit 3, never claims `PROVED`; cannot be combined with `--cert` or `--check-cert`, exit 2) |
| `--max-unroll K` | Per-branch symbolic loop unroll bound (default 32) |
| `--samples N` | Random inputs run through the concrete evaluator before solving (default 16; step 4 of "How it works") |
| `--seed SEED` | Seed of those random inputs (default 1) |
| `-D`, `--define NAME[=VAL]` | Preprocessor macro passed when compiling a `.metal` file (repeatable) |
| `--fc INDEX=TYPE:VALUE` | Function constant value for `[[function_constant(INDEX)]]` (repeatable, same syntax as `airlean kernel --fc`, e.g. `--fc 0=bool:true --fc 1=uint32:4`) |
| `--jobs N` | Parallel CaDiCaL workers when slicing multi-goal proofs (default `min(4, os.cpu_count() or 1)`) |
| `--slice` / `--no-slice` | Force or disable per-goal parallel CaDiCaL slicing (default: enabled for multi-goal proofs unless `--cert` is used without `--slice`; `--check-cert` auto-detects single vs `slices/` layout) |
| `--no-cache` | Disable the local untrusted LRAT slice proof cache under `out/cache/prove_lrat/` (cache hits still always re-run Lean's verified `LRAT.check`) |
| `--equiv KERNEL2.metal` | Prove byte-for-byte device-memory equivalence between `KERNEL.metal` and `KERNEL2.metal` on all inputs satisfying the spec's `require`s (`Prove.proveEquiv_sound` / `Prove.proveEquiv_sound_sliced`); use `--kernel2 NAME` when the second kernel's entry function name differs from the spec's `kernel` |
| `--kernel2 NAME` | Entry function name in `--equiv KERNEL2.metal` (defaults to the spec's `kernel` name) |
| `--cert DIR` | Save `manifest.json` (SHA-256-bound) plus, for non-trivial proofs, the CNF(s) and checked LRAT proof(s) (`formula.cnf` + `proof.lrat`, or `slices/<i>.{cnf,lrat}` with `--slice`; trivial goals write `manifest.json` with `mode: "trivial"` and no CNF/LRAT files) |
| `--check-cert DIR` | Verify `manifest.json` against the current kernel name, source, compiled AIR, spec, `-D` defines, `--fc` constants, compile options, artifact checksums, and (with `--equiv`) `equiv_source_sha256`/`equiv_air_sha256`/`kernel2`, then re-derive the formula(s) and check the saved LRAT proof(s) with Lean's verified LRAT checker (trivial certificates have no CNF/LRAT files): `PROVED` when all accept, else `UNKNOWN` |
| `--gpu` | Replay a `REFUTED` answer's inputs on the GPU (see the table above) |
| `--json [FILE]` | Also write the result as JSON to `FILE` (or stdout when omitted or `-`) |
| `--debug` | Print the traceback of an AIRLean error |

### Writing a spec

One statement per line, `#` starts a comment.

```
kernel add_u32                 # the kernel function
grid 256                       # threads in the grid (x [y z]), as dispatchThreads
threadgroup 64                 # threads per threadgroup (x [y z])
buffer 0 a u32[256]            # [[buffer(0)]]: 256 u32, any contents
buffer 1 b u32[256]
buffer 2 out u32[256]
buffer 3 n u32                 # one u32, any value; `n` reads n[0]
buffer 4 k u32 = 7             # fixed contents (one value per element)
threadgroup_memory 0 256       # [[threadgroup(0)]]: 256 bytes
const N = 256                  # a named constant
require n <= N                 # inputs considered (any number of lines)
ensure for i in 0..N: out[i] == (i < n ? a[i] + b[i] : old(out[i]))
```

* Element types: `u8 u16 u32 u64 i8 i16 i32 i64 f16 bf16 f32`. Every buffer argument the kernel
  uses must be given; a buffer that is not fixed has arbitrary contents, outputs included.
* In a `require`, `b[e]` is the element before the launch; in an `ensure`, after it, and
  `old(...)` reads before it. An index past the end of a buffer reads 0.
* `for v in lo..hi:` repeats a condition for `v = lo .. hi-1` (constants; nest them freely).
* Operators as in C, with C's precedence (so `x == a ^ b` is `(x == a) ^ b`):
  `?: || && | ^ & == != < <= > >= << >> + - * / %`, unary `- ! ~`. Integers wrap at their width;
  comparisons, `/`, `%` and `>>` are signed for `iN`. `/` and `%` by zero follow SMT-LIB (all
  ones, the dividend). Both operands have one type: a literal takes the other operand's type
  (it must fit), and loop variables and constants take any integer type; otherwise convert with
  `u32(x)`, `i64(x)`, `f32(x)`, ... (integers are truncated or extended by their own sign; int
  to float, float to int, and float to float convert as AIR does).
* Floats are bit-exact IEEE values of the Lean float model (`Sem/Float`): non-approximate `+ - * /`
  round once (to nearest even, subnormals flushed when the module is compiled with denormals off),
  `fma(a, b, c)` rounds once, `< <= > >=` are IEEE ordered comparisons, and `==` / `!=` compare
  **bit patterns** (so a NaN equals the same NaN, and `-0 != 0`). `bits(x)` is the pattern as an
  unsigned integer. Instructions flagged as approximate by `Sem/ApproxRules.lean` (including
  fast/relaxed `fcmp` and fast-math float contractions) are not treated as exact: prove mode returns
  `UNKNOWN` rather than proving or refuting through them. For non-loaded 32/64-bit `udiv`/`urem`
  (the Apple GPU dividend anomaly in `[2^32 - 128, 2^32)`), `markProveApprox` leaves literal
  constant dividends outside that range exact, marks literal constant dividends inside it — as well
  as non-constant foldable dividends (`folds a`, unconditionally) — approximate (`UNKNOWN`), and
  emits a symbolic exclusion obligation (`noteUdivCond` / `udivSafeLane`) for non-foldable
  non-loaded dividends.
* `sum(k, lo, hi, e)` adds `e` for `k = lo .. hi-1`; `min`, `max`, `select(c, a, b)`; float
  built-ins `fabs`, `fmin`, `fmax`, `floor`, `ceil`, `trunc`, `rint`, `round`, `saturate`, and
  `sqrt`.

The [examples](../examples/prove/) are complete specs: a bounds-checked add (`add`), a gather
from an index buffer (`gather`) and the same without the check (`gather_unchecked`, REFUTED: an
index past the end reads outside `src`), a threadgroup tree reduction with barriers (`reduce`), the same over four threadgroups
(`reduce_groups`) and the loop stopping one step early (`reduce_short`, REFUTED), a prefix scan (`scan`), a hash of shifts,
rotates and multiplies (`bits`), a float `fma` (`axpy`), and a scatter to computed indexes
(`scatter`, REFUTED: `idx` is unconstrained, so an index past the end of `out` writes out of
bounds, caught by concrete samples and modelled symbolically by `scatterStore`). `index.metal` gathers
through 32- and 16-bit indexes: a signed index shifted by a constant into a pointer offset into
the buffer (`index_shift`; `index_shift_wide`, REFUTED, declares the buffer too short for it) and
a zero-extended `ushort` (`index_u16`).

`int` arithmetic in Metal must not overflow: the AIR carries `nsw`, and an overflow is poison.
Prove mode treats every such overflow as a failed obligation, so a signed reduction needs a
`require` that bounds its inputs (`reduce.spec`).

### How it works

1. **Symbolic evaluation** (`lean/AIRLean/Prove/{Exec,Codec,Simd,Run}.lean`). The kernel's code, as
   `Sem.Eval.prepare` lays it out for the concrete evaluator, runs one instruction at a time on
   symbolic values (scalars, pointers, vectors, and aggregates): bit-vector terms over the input
   bytes (`Symb.Formula` nodes, shared by construction). Five float operations (`fneg`, `fabs`,
   `fcmp`, `fminmax`, `fsat`) are bit-blasted directly into exact `QF_BV` DAG nodes
   (`Prove/FloatBV.lean`, proved in `Prove/FloatBVSem.lean`); the remaining float operations
   (`+ - * /`, `fma`, rounding, `sqrt`, `fdim`, `fmod`, `step`, `divide`, `fmax3`/`fmin3`/`fmedian3`,
   `clamp`, and int↔float / float↔float conversions) are encoded as uninterpreted opaque DAG nodes
   (`Dag.opaque`), so in the SAT formula they satisfy congruence only (equal operation and operands
   imply equal results), not IEEE algebraic identities such as commutativity or associativity
   (though the concrete Lean model `Sem/Float` evaluates them bit-exactly). A
   branch on a symbolic condition forks the thread; the paths are merged at the next barrier or
   SIMD-group collective. Inside each barrier interval, threads run until they exit, reach a
   barrier, or arrive at a SIMD-group collective (`runEpochLoop`), and waiting SIMD groups fire
   deterministically via `Prove/Simd.lean` (`symCombine`) without ending the race-check epoch. What
   the concrete step would turn into poison or a fault (a signed overflow under `nsw`, a shift by
   the width, a division by zero, an access out of bounds, or reading an inactive lane in a SIMD
   shuffle) becomes an **obligation** that must hold. A load or store at a computed offset
   `(k + ext(y)) * size` (element `size` a power of two), with `y` an index of any width extended
   by `zext` or `sext`, accesses element `j` when `y = j - k` at `y`'s own width (with `j - k < 2 ^ width`
   so narrow indices never wrap into a second element), and a term compared with a constant is
   compared at its own width (`x + c = j` is `x = j - c`, `zext x = j` is `x = j`), so a 32-bit
   index and the spec's index for it give the same small comparisons. A symbolic-offset store
   (scatter) emits an in-bounds obligation, updates each candidate byte conditionally with `ite`,
   and records its per-byte write guard (`wcond`).
2. **Race check.** In each barrier interval (accumulated across all SIMD-group collective rounds in
   that interval) no byte one thread writes may be read or written by another (`Phases.RaceFree` on
   the byte footprints). Symbolic-offset reads (gathers) record per-byte read guards (`rcond`,
   proved in `Prove.gatherReads_ok`) rather than treating the entire buffer as unconditionally read,
   and symbolic-offset stores (scatters) record per-byte write guards (`wcond`). Unconditional
   conflicting writes fail immediately; symbolic reads and writes emit linear-size (`O(T)`)
   non-overlap obligations (`¬(prevW ∧ guardW)`, `¬(prevR ∧ guardW)`, `¬(prevW ∧ guardR)`), proved
   sound in `Prove.raceCheck_ok`. Then `Phases.phased_det` says every schedule of the launch ends
   with the memory of this phased run. A launch of several threadgroups runs them one after another
   (the threads of all of them as one group when the kernel has no barrier, collective, or
   threadgroup memory), and `Ctx.crossRaceCheck` emits symbolic per-byte disjointness obligations
   across threadgroups' accumulated device footprints (`rcond`/`wcond`, proved in
   `Prove.crossRaceCheck_disjoint`), so their order does not matter even when threadgroups use
   symbolic offsets into the same buffer.
3. **The goal** `requires → obligations ∧ ensures` (the spec elaborated on its own DAG first,
   its after-bytes then replaced by the symbolic final bytes) is augmented with sound
   division-bound facts (`Symb.Prog.withDivFacts`), simplified and bit-blasted (`Symb.Prog.cnfS`),
   and decided by CaDiCaL — either as a single formula (`proveOKSym`) or split into per-obligation
   and per-`ensure` slices solved in parallel across `--jobs` workers (`proveOKSliced`) — and each
   proof is checked by Lean's verified LRAT checker (`Symb.Prog.holds_of_check_divFacts`).
   Symbolic path exploration also prunes infeasible branch and `switch` arms whose guard
   contradicts the active path condition (`RunSem.ex_branch_pruned`), avoiding exponential path
   blowup on repeated guards.
4. **Concrete runs.** Before solving, `--samples` random inputs (default 16) run through the
   concrete Lean evaluator (`Sem.GroupEval` threads under `Sem.Group`'s scheduler, as
   `lake exe airlean-bin leaneval`); each run checks that the symbolic evaluation predicts every byte of
   every buffer, and is a counterexample if it breaks the spec. A solver model is run the same
   way before it is reported. A disagreement is `UNKNOWN`, never an answer. A run that used a
   value the semantics leaves open (undef, an approximate float result, threadgroup memory read
   before it is written, an inactive lane of a SIMD-group function) shows nothing. When step 1
   fails (an unsupported construct, a possible race), the random inputs still run, and one on
   which the kernel faults or breaks an `ensure` is a `REFUTED` answer.

### What is trusted

A PROVED answer rests on three families of Lean theorems (`lean/AIRLean/Prove/Sound.lean`,
`lean/AIRLean/Prove/CrossRace.lean`, and `lean/AIRLean/Prove/EquivSound.lean`, no axioms beyond
Lean's standard three): `proveCheck` answers PROVED only when `Prove.proveOKSym` or
`Prove.proveOKSliced` (or `proveEquivOKSym` / `proveEquivOKSliced`) accepts the run (the DAG's
well-formedness checks, the pruned formula(s) with `withDivFacts`, and Lean's LRAT check of the
solver's proof(s), plus pairwise disjoint inter-threadgroup device footprints `Ctx.crossRaceCheck`
for order-independent and grid theorems):

* **`Prove.prove_sound` / `Prove.prove_sound_sliced` (`Prove/Sound.lean`):** on every input that
  has the launch's fixed bytes and meets the `require`s, every complete sequential index-order
  execution of the threadgroups under any per-threadgroup schedule (`Phases.phased_det`) has every
  thread return, ends with the same final device memory (all accesses in bounds), and meets the
  `ensure`s.
* **`Prove.prove_sound_order_indep` / `Prove.prove_sound_grid` (`Prove/Sound.lean`, via `Prove/CrossRace.lean`):** add
  independence from the permutation of threadgroups (`order_exec_det`) and from concurrent
  grid-level interleaving across non-empty threadgroups (`grid_det_of_runFp`, via `Grid.GStep`,
  `Grid.grid_seq_det`, and `Grid.tg_det`).
* **`Prove.proveEquiv_sound` / `Prove.proveEquiv_sound_sliced` (`Prove/EquivSound.lean`, for
  `--equiv`):** cover sequential index-order threadgroup-by-threadgroup execution when both kernels
  agree on device-vs-threadgroup classification (`c1.isTg l = false → c2.isTg l = false`) and
  fixed-byte constraints (`c1.Fixed m0`, `c2.Fixed m0`), yielding byte-for-byte equal final device
  memory (not threadgroup permutation independence or concurrent grid interleaving).

The symbolic evaluator, path pruning, path merging, race checks, cross-threadgroup footprint
disjointness, and term builder are proved against `Sem.Eval.step` ([lean.md](lean.md), "Prove mode").

Still trusted:

* The Lean model of AIR (`Sem`), its approximation gate (`Sem/ApproxRules.lean`, `withRules`/`analyze`),
  its parser, and Apple's compiler producing the AIR that runs.
* The spec's meaning: the elaborator (`Prove/Spec.lean` `elabCond`, assembled via `Prove/Goal.lean` `specPart`) turns the spec into conditions over the
  bytes before and after the launch; the theorem is about those conditions.
* Executions in which some thread faults or waits forever are outside the theorem (it covers
  executions in which every thread halts; the scheduler's clean runs are such executions,
  `Group.loop_star`).
* Not trusted: CaDiCaL (its proof is checked), the trimming of the proof before the check. The
  random concrete runs remain as a second check of the evaluator.
* Certificate integrity (`--cert` / `--check-cert`): `manifest.json` binds the saved proof
  artifacts to the kernel name, the SHA-256 digests of the spec, compiled AIR, `.metal` source
  (when compiled), `-D` defines, `--fc` function constants, compile options, saved proof artifact
  checksums, and (for `--equiv`) `equiv_source_sha256`, `equiv_air_sha256`, and `kernel2`;
  any mismatch is rejected before checking.

### Limits

Prove mode verifies a **fixed concrete launch** (`grid`, `threadgroup`, fixed buffer sizes, and
fixed `--fc` values), not parameterized over arbitrary launch sizes; hitting `--timeout` or the
`--max-unroll` loop bound yields `UNKNOWN`. Uninitialized private memory reads and
`simdgroup_matrix` writes to read-only `constant` memory (address space 2) are treated as
faults/obligations. As noted above, opaque float arithmetic operations (`+ - * /`, `fma`, etc.)
reason by congruence only in the SAT encoding rather than IEEE algebraic identities.

Not evaluated symbolically (the answer is `UNKNOWN`, or `REFUTED` when a random input breaks the
spec): atomics, generic pointers, `undef`/`poison` constants,
loads or stores at computed offsets of elements whose size is not a power of two,
pointer-integer casts (`ptrtoint`/`inttoptr`), `memcpy`/`memset` with non-constant lengths or offsets,
`llvm.lifetime.start` with non-constant size or offset,
approximate float functions and instructions flagged by `Sem/ApproxRules.lean` (such as
fast/relaxed `fcmp`, fast-math float contractions, literal constant `udiv`/`urem` dividends in the
`[2^32 - 128, 2^32)` hardware anomaly range, and non-constant foldable dividends (`folds a`), which
are marked approximate unconditionally — non-foldable non-loaded dividends stay symbolic with an
exclusion obligation via `noteUdivCond`), `double`, loops whose
trip count depends on the inputs, more than 512 paths per thread and interval. Proved constructs
include vector and aggregate values in registers and memory (`float4`, `half4`, `uint4`, packed
`<N x i1>`, structs, arrays, `extractelement`/`insertelement` with constant or dynamic indices,
`shufflevector`, `extractvalue`/`insertvalue`, and `bitcast`, proved in `Prove/CodecSem.lean`),
deterministic SIMD-group and quad-group collectives (`simd_sum`/`product`/`min`/`max`/`and`/`or`/
`xor`, `simd_prefix_{in,ex}clusive_*`, `simd_any`/`all`/`ballot`/`active_threads_mask`/`is_first`,
`simd_broadcast_first`, `simd_shuffle*`, `simd_rotate*`, `quad_*`, `simdgroup_barrier`, and
`simdgroup_matrix_8x8` `init_filled`/load/store/multiply-accumulate, proved
in `Prove/SimdSem.lean`, `Prove/RunSem.lean`, and `Prove/GroupSem.lean`),
thread-private `alloca` (constant and symbolic offsets, `llvm.lifetime.{start,end}`, and
merging across threadgroup barriers), non-inlined calls of defined helper functions (with call stack
and `alloca` cleanup on return), pointer comparisons (`icmp` on pointers), constant-length
`llvm.memcpy`/`llvm.memmove`/`llvm.memset` across private and shared memory, symbolic `switch`
statements, exact-width (`k.bits`) float values that round-trip across store/load and
`bitcast`, `fptosi`/`fptoui`,
`air.convert[.sat].*` (`f→f`, `i→f`, `f→i`, and `i→i` saturating and non-saturating), exact
scalar float intrinsics (`fabs`, `fmin`/`fmax`/`minnum`/`maxnum`, `floor`/`ceil`/`trunc`/`rint`/
`round`/`nearbyint`/`roundeven`, `saturate`, `sqrt`, `fdim`, `fmod`, `step`, `divide`,
`fmax3`/`fmin3`/`fmedian3`, `clamp`, `fma`), and integer intrinsics (`fshl`/`fshr`, min/max,
`minmax3`, `clamp`, `median3`, `rotate`, `air.abs`, `llvm.abs`, `abs_diff`, `add_sat`/`sub_sat`/
`llvm.{s,u}{add,sub}.sat`, `hadd`/`rhadd`, `mul_hi`/`mad_hi`, `expect`, and
`normalize_function_constant_predicate`, all proved in `Prove/PrivSem.lean`, `Prove/IntObl.lean`,
and `Prove/FloatBounds.lean`).

---

## Static 32-bit address-overflow analysis (`airlean.checks.overflow`)

`python -m airlean.checks.overflow` looks for address computations (GEP indices and pointer offsets)
done in 32-bit (or narrower) integers that can wrap while the exact address is still inside a
buffer. For each such access it reports the smallest buffer it found that makes the wrap
happen, and the argument, thread-id and loop values that get there. It needs no GPU run and no
large allocation.

Tiers:
- A wrap that Lean finds in a thread of a recorded launch is **DEFINITE** ("Lean decides" below).
- A report of the search is **SUSPECT**: a lead for a reproduction, never a bug by itself.
  Whether the host ever passes such sizes is outside the kernel.

```
python -m airlean.checks.overflow FILE.ll | DIR | LIB.metallib | RECORDING.jsonl  [-k REGEX]
       [--sample N] [--cap 64G] [--conflicts 50000] [--kernel-work 150]
       [--budget 600] [--index AIR_DIR] [--json OUT.jsonl]
       [--no-sibling-filter] [--all] [--jobs N]
```

Inputs:
- **`.ll` files** (or a directory of them). Compile with `-gline-tables-only` to get
  `file:line` for both the access and the wrapping operation.
- **metallibs**, one function at a time; `--jobs N` analyses N kernels at once in worker
  processes, with the same results in the same order.
- **recordings**: AIR is resolved via `air.link.linked_ll_for_dispatch` (linking visible/linked functions
  and dynamic libraries when present). Each distinct `(kernel, code, function constants)` runs the
  free-size SAT search once (with its function constants specialised and recorded `setBytes` values
  shown next to trigger values), and runs recorded-launch DEFINITE checks across all distinct
  `(dispatch_kind, grid, tptg, recorded constant values)` launches (up to 32 per kernel, keeping the first
  dispatch and prioritizing largest grids). `--index` names AIR directories for recordings of
  ahead-of-time compiled kernels (MLX).

One line is printed per report, sorted by the smallest triggering buffer. Its form (one line in
the output, wrapped here; brackets mark the parts that appear only when they apply):

```
SUSPECT overflow  KERNEL  ACCESS ARG: BITS-bit OP [FLAGS] at SITE wraps (exact VALUE);
  access at SITE; needs a buffer of >= SIZE [(proved > SIZE)] (>= N elements of E B);
  trigger: NAME=VALUE [(recorded VALUE)], ... [; also wraps: OP at SITE (>= SIZE), ...]  [TAGS]
```

- `ACCESS ARG`: the load, store, atomic or call and the buffer argument it addresses.
- `BITS-bit OP [FLAGS] at SITE`: the culprit, the narrow operation that wraps while its operands
  are still exact, with its `nsw`/`nuw` flags; `SITE` is `file:line` when the AIR has line
  tables, else the AIR line. `exact VALUE` is the value it would have without wrapping.
- `access at SITE`: where the access itself is.
- `needs a buffer of >= SIZE`: the smallest accessed buffer found that makes the wrap happen, in
  bytes and in elements of the access's size; "proved > SIZE" when a lower bound is proved.
- `trigger`: the model's values of the kernel arguments, constant-buffer scalars, function
  constants, thread-position builtins and loop counters, with the recorded value beside a
  scalar a recording gives.
- `also wraps`: other products on the same address that can wrap.
- `TAGS`: `data-dependent` (the offset uses a value loaded from device memory), `mixed-width`,
  `16-bit only` (printed when all wrapping operations are narrower than 32 bits) and `64-bit sibling` (the last two are hidden without `--all`).

A DEFINITE report names the kernel, the access, its argument and AIR line, the wrapped and the
exact 64-bit offset, and the thread of the recorded launch where it happens.

A summary line on stderr counts kernels, accesses, reports, hidden reports, undecided accesses,
kernels with errors, accesses Lean proved clean, and (when non-zero) `, N kernels Lean could not
analyse`. `--json` writes JSON lines (JSONL), one JSON object per analysed kernel (`kernel`,
`lean_definite`, `lean_clean`, `lean_error`, `accesses`, `narrow_accesses`, `unknown`, `error`,
`seconds`, `ll`, plus its `reports` array of SUSPECT reports). Exit status: `1` if any DEFINITE
overflow is found, `0` otherwise (`2` on usage error;
a missing or stale `overflowcheck`, a crash or a timeout stops the run with exit `4`,
[usage.md#exit-codes](usage.md#exit-codes)).

### Lean decides

Everything runs in Lean: `lake exe airlean-bin overflowcheck` (or the `lean/.lake/build/bin/overflowcheck`
shim forwarding to `airlean-bin`, created by `airlean setup --lean`, using CaDiCaL from the wheel bundle, `AIRLEAN_CADICAL`, the elan
toolchain / `elan which cadical`, or `PATH`;
[lean.md](lean.md#what-lean-decides) has the model and the
theorems). Before lowering, `Overflow/Inline.lean` performs bounded inlining of defined
same-module helper functions (`maxDepth = 4`, `maxCalls = 32`, `maxBlocks = 256`) so address
arithmetic inside helper routines is analyzed inline.
`airlean/checks/overflow.py` sends each kernel's `.ll`, recorded launch and function
constants, and prints the answers. For each access:

1. **Clean.** An interval analysis with a checked certificate. An access it proves clean (no
   narrow value on the offset's computation wraps, under the realism assumptions below) is not
   searched (`clean_sound`, `acc_exact`).
2. **DEFINITE.** With a recording, the corner threads of the recorded launch run in the Lean
   model. A wrap there that reads no loaded data (nor a function constant or argument the
   recording has no value for), stays inside a buffer of at most `--cap` bytes and passes no
   `nsw`/`nuw` operation is printed as **DEFINITE overflow** (`run_sound`, `definite_sound`).
   A wrap on an `nsw`/`nuw` operation is undefined behaviour, which the compiler may evaluate in
   64 bits, so it is never DEFINITE.
3. **MAYWRAP.** Every other access is searched for a SUSPECT report (next section). So is every
   access of a kernel the interval analysis cannot analyse (the summary counts those kernels).
   A kernel Lean's AIR parser rejects is not searched: it is reported with an error, as not
   analysed.

The search also runs in `overflowcheck` (`lean/AIRLean/Overflow/Search.lean`; terms in
`Term.lean`, the checked solver calls in `Solve.lean`). `tests/symb/test_overflow.py` pins its queries
and reports against frozen Lean answers in `tests/fixtures/lean_answers/overflow.json`.

### The search (SUSPECT reports)

1. **Values.** Each integer SSA value is tracked as a pair:
   - `W`: the IR value, a bit-vector of the IR width that wraps like the hardware;
   - `E`: the exact value, a 128-bit bit-vector that does not wrap.

   Both are built from the same sources: kernel scalar arguments; scalars loaded from `constant`
   buffers at constant or dynamic offsets (dynamic `constant` loads use realism ranges in free-size
   mode and count as data in recorded launches); function constants; thread-position builtins;
   loop counters; non-escaping private stack `alloca`s with constant-offset store-to-load
   forwarding (unforwarded written allocas stay unproven in interval analysis); and device-memory
   loads, which are unconstrained and tag the report `data-dependent`.

   Operations:
   - `sext`/`zext` extend `W` and keep `E`; `trunc` keeps `E`, so a narrowing cast is itself a
     wrap site; `(x << k) >> k` (C `short`/`char` arithmetic) also counts as one.
   - `add`/`sub`/`mul`/`shl` of 32 bits or fewer are candidate wrap sites. 64-bit arithmetic
     is assumed not to wrap.
   - `and`/`or`/`xor` and well-defined divisions are exact; division by zero and signed
     `sdiv`/`srem` overflow (`INT_MIN, -1`) are treated as poison/wrapped (and unsigned
     `udiv`/`urem` falls back to the IR value if an exact operand is negative). A disjoint `or`
     with a constant counts as an `add`.
   - `W` is the low bits of `E` (one multiplier circuit for both), so "W != E" asks whether
     the high bits are non-zero.
2. **Control flow.** The checks a kernel makes on its own indices become constraints on both
   the IR and the exact values:
   - each access gets the branch conditions of its dominator chain, and the loop condition of
     every loop involved;
   - a header phi with an invariant step becomes `init + k * step`, with `k` a per-loop counter;
   - an accumulator stepped by a choice of two invariants (`acc += c ? a : b`, for example
     offsets stepped by a mask) becomes `init + j * a + (k - j) * b` with `0 <= j <= k`. This
     over-approximates (`j` is free, whatever pattern `c` follows); the trigger asks for few
     steps (`j <= 16`) in many iterations (`k >= 1024 j`, else `k >= 2 j`), so it is a thread for
     any pattern that takes `a` often enough. Any other accumulator becomes a choice between its
     entry value and one unrolled iteration; if it is a narrow add, sub, mul or shl and no wrap
     is found, the access is undecided, not clean;
   - a loop that runs while `x != y` (with `x` moving and `y` invariant) is strengthened to
     "x has not passed y";
   - both versions (`W` and `E`) of each condition must hold: a bounds check that passes only
     because its operands wrapped is not this bug class.
3. **Query.** For the byte offset of every load, store, atomic or pointer argument of a call
   into a buffer, CaDiCaL is asked for a model where all of these hold:
   - `0 <= E_off` and `E_off + size <= cap` (64 GiB by default);
   - `sext(W_off) != E_off`;
   - `E_off + size > 2^(w - 1)` where `w = min(widest narrow op, 32)` (e.g. `2^31` for 32-bit,
     `2^15` when only 16-bit arithmetic is involved, `2^7` for 8-bit); this removes models where
     huge intermediates cancel out, such as a wrapped product minus a large offset;
   - the path and loop conditions above.

   Queries are decided as `lake exe airlean-bin symbcheck` decides them: an unsatisfiable answer counts
   only when Lean's verified LRAT checker accepts CaDiCaL's proof (checked in parallel with the
   search), and a model only when the formula, evaluated in Lean, holds on it. Summands of the
   offset that contain no narrow arithmetic are folded into one free non-negative value `R`;
   before the report, `R` is set equal to those summands with the model's wrapping values
   fixed, so the reported offsets and trigger are a thread's. If no thread has those values,
   the access is undecided.
4. **Realism constraints** (assumptions, not proofs):
   - lane < 32, SIMD-group index < 32, quad lane `qlane < 4`, quadgroup index `qgid < 256`,
     linear thread index `lindex < 1024`, and `lid < 1024`;
   - 1 <= threads per threadgroup <= 1024 along each axis (with `>= 1` lower bounds on grid/dispatch
     size builtins `tptg`, `tgpg`, `tpg`, `spg`, `qpg`), and their product is at most 1024;
   - `lid < tptg`, `tgid < tgpg`, `tid < tpg`, `tid = tgid * tptg + lid`, and `tgid * tptg < 2^32`
     per axis;
   - each grid dimension is below 2^31, and the whole grid has at most `cap` threads;
   - signed scalar arguments, constant-buffer scalars and function constants are >= 0;
   - 64-bit scalars, and every other 64-bit leaf (loaded data and call results included), are
     in `[-2^40, 2^40)`;
   - a narrow `mul`/`shl` result is >= 0 (except when the kernel multiplies or shifts a
     negative constant, as in the mask `-1 << n`), and loop counters do not wrap.
5. **Minimisation.** A coordinate descent: free one source value at a time, substitute the
   others' values from the current model, and bisect the end address; repeat up to three
   rounds, then try other phi choices. A final `end < best` query gives a proved lower bound
   ("proved > X") when it is unsatisfiable. The reported size is the smallest trigger found, not
   always the true minimum.

   Limits count solver work, not seconds, so a kernel gives the same reports in every run on
   one toolchain: `--conflicts` for the first query of an access (20,000 for the others), a
   work budget for the minimisation of one access, and `--kernel-work` per kernel (no access is
   started past it). Each kernel has its own table of terms, so results do not depend on the
   kernels analysed before it. `--budget` (600 s) is the only wall-clock limit, a safety cap: a
   kernel that runs past it stops with an error, and the reports made before stand.
6. **Report.**
   - The culprit is an operation that wraps while its operands are still exact. A wrapping
     `mul`/`shl`/`trunc` is preferred over an `add`/`sub`: when the model's culprit is an
     `add`/`sub`, one more query asks for a model of the same size or smaller where a product
     on the address wraps the same way. A model with no such operation is dropped.
   - The `nsw`/`nuw` flags of the culprit are printed. A signed wrap is undefined behaviour, so
     the GPU compiler may compute it in 64 bits, and then nothing goes wrong at run time.
   - Other products on the same address that can wrap get their own short query and are listed
     as "also wraps".
   - Undecided queries (conflict limit reached) are retried with shuffled assertion orders and a
     smaller limit; those still undecided are counted, never reported.
   - Hidden unless `--all`: reports whose wrapping operations are all narrower than 32 bits
     (they need far more threads along one dimension than hosts launch), and kernels with a
     64-bit sibling in the same library (an `int`/`int32`/`uint`/`uint32`/`i32` token replaced by
     `long`/`int64`/`ulong`/`uint64`/`i64`, or a `large` variant such as MLX `..._large`,
     `large_...`, and `g1large_...`); `--no-sibling-filter` shows the latter only. (Recordings
     `.jsonl` carry no full library kernel listing, so the 64-bit sibling filter does not apply to
     `.jsonl` inputs.)

`tests/kernels/overflow_cases.metal` and `tests/symb/test_overflow.py` pin the behaviour: flagged
32-bit products, unflagged 64-bit and bounded products, accumulators, the negative-constant
mask, the per-kernel work budget, and independence from earlier kernels.

### Confirming reports on the GPU: the large-stride family

`airlean/fuzz/large_stride.py` (`airlean dev fuzz --lib mlx --oracle large-stride`, see
[developer.md](developer.md#large-stride-oracle-32-bit-index-overflow)) turns reports of this kind into
CONFIRMED findings by running them on the GPU. Per op:

1. **Stride from the tile shape.** The wrapping term is `mult * L` for a row, sequence, head or
   batch stride L, where `mult` is the largest in-tile or per-step multiplier of the kernel (for
   example 31 for the last row of a 32-row tile). The trigger L is the smallest multiple of the
   alignment with `mult * L > INT32_MAX` (or `UINT32_MAX`); the control L is the largest with
   `mult * L + width - 1 <= limit` (`stride_pair`).
2. **View, not copy.** A view (`mx.as_strided`) of a zero buffer of about 1.5–4.4 GiB, filled by lazy
   slice updates so the peak is one buffer. Only the rows the view touches hold data.
3. **Exact reference.** Small integers or 0/1 data and analytic results, so the check is exact.
4. **Tiering.** CONFIRMED needs a wrong trigger, an exact control, an exact CPU stream or small
   contiguous copy, the same wrong positions in a second fresh process and, when the wrapped
   address lands inside the buffer (in front of the view), an exact run with the right values
   written there (landing proof). Anything else is SUSPECT.

For llama.cpp, `python -m airlean.targets.ggml audit --src LLAMA_CPP --families large-offset`
runs ggml ops on
the Metal backend against the CPU backend with operands whose byte offsets cross 2^31 and 2^32
(strided views and offset views into a sparse base buffer, and dense tensors past 4 GiB). Each
trigger has a control, the same case below 2^31 (`cases.control_of`); a wrong trigger is
CONFIRMED only when its control is exact (`runner.audit`).

### Limitations

- **Host-side truncations are invisible.** The analysis sees only the kernel: a size the host
  already narrowed, or a value narrowed before the kernel uses it, is not found.
- **Host guards are invisible.** Kernels the host launches only below 2^31 elements are
  flagged, for example PyTorch's elementwise and reduction kernels behind TensorIterator's
  32-bit indexing split, or kernels chosen by size with no 64-bit sibling in the name. On a
  PyTorch library most reports are of this kind; check the host before trying a repro.
- **One-buffer sizes.** The minimal size covers only the accessed buffer. A trigger can imply
  much larger other buffers, such as a huge grid or stride; the total-thread bound removes the
  worst of these.
- **Undecided accesses.** Products of two unknowns are hard to bit-blast; some accesses run out
  of conflicts or work. They are counted, never reported. A hard access can be undecided under
  one limit and found under a larger one, and results can change with the CaDiCaL version.
- **The minimum is not proved** unless "proved > X" is printed. The trigger is one model, not
  necessarily a launch a real host would make.
- **Realism constraints can hide bugs**: bugs that need negative strides, more than 2^31
  threads along one grid dimension, or wraps of a loop counter itself; accumulators other than
  `acc += c ? a : b` are followed for one iteration (undecided when nothing wraps there, never
  clean).
- **Bounded inter-procedural precision.** Defined same-module helper functions (including linked
  visible helpers) are inlined up to bounded caps (`maxDepth = 4`, `maxCalls = 32`,
  `maxBlocks = 256`; `Overflow/Inline.lean`). External calls or recursive/deep helpers past the
  inlining caps fall back conservatively to unproven in interval analysis (preventing false cleans)
  and offset 0 / unconstrained return values in the SAT search.
- **Data-dependent addresses** (an index loaded from device memory) are reported but tagged; the
  loaded value is unconstrained.

---

## Wave 1–9 formal and static analyses (`airlean-bin wavecheck`)

All Wave 1–9 static checkers, relational verifiers, and hardware litmus gates execute inside the
compiled persistent Lean 4 JSON-RPC server `airlean-bin wavecheck` (57 ops at ~0.1 ms warm latency,
zero `lake env lean --stdin` in production; `airlean/lean/wavecheck.py`):

- **Whole-archive `.metallib` audit (`airlean metallib-audit`):** parses binary `MTLB` containers
  in pure Lean (`IR/Metallib.lean`), verifies per-function `HASH` integrity across all 9 shader
  kinds (`vertex`, `fragment`, `kernel`, `unspecialized`, `visible`, `stitchable`, `intersection`,
  `mesh`, `object`), lifts bitcode (`IR/BitcodeLift.lean`), and runs static AIR lints
  (`Verdict/Lint.lean`, `Verdict/MslUbLint.lean`, `Verdict/TileMaskLint.lean`,
  `Verdict/FrontierLint.lean`).
- **Determinism certification (`airlean verify-det`):** `Prove/DeterminismCert.lean` certifies
  strict bit-exact data-race-free kernels (`--mode strict`, rejecting float atomics) or
  bounded-drift float-atomic kernels (`--mode bounded`), and refutes nondeterministic witnesses.
- **WebGPU / Vulkan translated-AIR admission gate (`airlean webgpu-gate`):** combines
  `Prove/GuardAudit.lean` (catching zero-length underflow and signed bounds bypasses),
  `Prove/RobustnessCert.lean`, `Prove/ExecBudget.lean`, and `Prove/SpinDeadlock.lean` on
  Naga/Tint-translated AIR (`IR/Parse.lean` supports Naga/Tint empty `asm sideeffect "", ""()`
  calls).
- **Constant-time secret non-interference (`airlean const-time`):** `Taint/ConstTimeCheck.lean`
  emits static secret-taint leads as `SUSPECT` (`taintOnly_never_definite`) and certifies `DEFINITE`
  secret-dependent branch leaks, address leaks, and select regressions only from concrete two-run
  relational witnesses.
- **AIR minimization (`airlean air-reduce`):** `IR/Reduce.lean` applies backward slicing around a
  target instruction line, branch simplification, and dead-code elimination while preserving CFG
  well-formedness (`reduceStep_preserves_wfCFG`, `backwardSlice_preserves_target`).
- **Batch-size invariance (`airlean check-batch-invariant`):** `Prove/BatchInv.lean` and
  `airlean/gpu/batch_invariant.py` check whether `B=1` vs `B=K` recordings switch PSOs, change
  threadgroup sizes, or scale grids non-linearly, and verify bit-exact ordered reduction tree
  congruence.
- **Cross-chip portability & host ABI checks:** `--target-profile SLUG|all` on `airlean check` /
  `analyze` runs `Verdict/PortabilityCheck.lean` against `HwProfiles` (M1/M2 48 KiB TG cliff,
  M5/M6 >64 KiB, M1–M5 vs M6 FTZ, `ls_tg`, NAX); `airlean kernel --abi-schema FILE` checks C/C++ or
  JSON host struct layouts against AIR via `Verdict/AbiLayout.lean`, `--auto` synthesizes launch
  specs from `AirInfo`, and `--tg-sweep` sweeps `{1, 7, 16, 32, 64, 256, 1024}` in Stage B.
- **Optimization oracle extensions (`airlean verify-opt`):** adds `Verdict/OptTraceGate.lean`
  (`--trace DIR`), `Verdict/CpuRefGate.lean` (`--cpu-ref PATH` / `--cpu-ref-symbol SYM`),
  `Prove/DualAd.lean` (`--dual-ad` forward-mode symbolic AD adjoint check), `Prove/FpExtract.lean`
  (automatic FP certificate extraction under `--equiv-tier bounded-error` when `--fp-cert` is
  omitted), and `Verdict/RepairHint.lean` (automatic structured `repair_hints`).
- **Hardware weak-memory litmus suite (`airlean hw-litmus`):** `Model/Litmus.lean` generates MSL
  litmus tests (`MP`, `SB`, `LB`, `IRIW`, `CoRR`, `WRC`, `RWC`) across threadgroup/device scopes,
  memory orders, and fences; `Verdict/LitmusGate.lean` separates MSL spec violations from
  `HwProfiles` drift while enforcing multi-run reproducibility (`litmusGate_single_run_never_confirmed`).
- **Generalized Metal domain checkers in `wavecheck`:** graphics/mesh/quad-uniformity/texel-race
  (`Sem/MeshState.lean`, `Sem/QuadUniform.lean`, `Sem/TexelRace.lean`, `Hazard/RenderFeedback.lean`),
  raytracing BLAS/TLAS/IFT/scratch ordering (`Hazard/AccelOrder.lean`), video/IOSurface NV12/P010
  stride & plane checks (`Api/IosurfaceCheck.lean`), DSP/FFT bit-reversal known-bits
  (`Overflow/BitRevKnownBits.lean`), parallel sort/scan/histogram/compaction/ring-allocator
  oracles (`Verdict/SortCheck.lean`, `Verdict/AlgoOracle.lean`, `Check/AllocRing.lean`), Metal 4
  stage-barrier/intermediates/allocator checks (`Hazard/Mtl4Order.lean`), bindless argument buffers
  and frame-ring/remanence/fence/host-lifecycle rules (`Api/ArgBufCheck.lean`, `Api/FenceRules.lean`,
  `Api/HostLifecycle.lean`, `Hazard/FrameRing.lean`, `Hazard/Remanence.lean`), and quantized block
  packing/repacking (`Sem/QuantFormat.lean`, `Prove/BlockPack.lean`, `Prove/RepackRoundtrip.lean`).
  All proofs are listed in [lean.md](lean.md).
