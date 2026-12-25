# Static and formal analyses

Beyond concrete GPU replay (stage A) and stage B's Lean AIR evaluator, AIRLean provides two
solver-backed formal analyses — symbolic all-threads execution (`--symbolic`, stage C) and
specification proving (`airlean prove`) — the
[static 32-bit address-overflow audit](#static-32-bit-address-overflow-analysis-airlean-bin-overflowcheck),
and the [Wave 1–9 compiled Lean formal & static analyses](#wave-19-formal-and-static-analyses-airlean-bin-wavecheck)
(`metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`,
`check-batch-invariant`, cross-chip portability, ABI layout, and `verify-opt` extensions).

## Symbolic execution (stage C)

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

**Where it runs.** Lean searches, confirms and proves natively via `lake exe airlean-bin leaneval --symb`
and `lake exe airlean-bin symbcheck` (`lean/AIRLean/Symb/`: `Term.lean` the terms, `Enum.lean` the
solver, `SVal.lean`, `Engine.lean`, `Intr.lean`, `Exec.lean` the executor, `Search.lean` the check,
its confirmation and proofs, `Sizes.lean` size mode, `TabSound.lean` term-table/SVal/`AMem.cut`/
`undef-use` soundness proofs, and `SymEvalProof.lean` `SymEval` soundness proofs; orchestrated from
`lean/AIRLean/Native/Pipeline.lean` and tested in `lean/CmdTest/NativeSuite*.lean` and
`airlean-test symbenum`).

**Requirements.** No z3: the terms, the enumeration and the search are AIRLean's own. Stage C
needs a current `airlean-bin` (`leaneval` / `symbcheck`) and a CaDiCaL binary (bundled in the macOS
arm64 wheel, `AIRLEAN_CADICAL`, the elan toolchain in `lean/lean-toolchain` / `elan which cadical`,
or `cadical` on `PATH`); `--symbolic` checks for them before any work and stops with exit 4 without
them, and the API raises `ToolError`.

- [Use](#use) and [Verdicts](#verdicts)
- [What is checked](#what-is-checked) and [Model](#model)
- [Confirmation](#confirmation) and [Evaluation](#evaluation)
- [Integration into the pipeline](#integration-into-the-pipeline) and [Queries for Lean](#queries-for-lean)
- [Limitations](#limitations)

### Use

`--symbolic` (supported on `airlean analyze`, `airlean check`, and `airlean stream`; not
`airlean kernel`) runs stage C on every launch whose threadgroups stage B did not all run: a
sampled grid, or one cut by the time limit.

```bash
airlean check --symbolic my_script.py
airlean analyze run.jsonl --symbolic --report report.md
# Direct Lean invocation on a launch directory or dumped solver query:
lake exe airlean-bin leaneval --symb LAUNCH_DIR
lake exe airlean-bin symbcheck QUERY.q
```

In size mode (`Symb/Sizes.lean`), host parameters (such as `setBytes` fields, `threads_per_threadgroup`,
`grid`, `buffer_length`, or `tgmem`) are represented as 64-bit bit-vectors constrained by a host
precondition (`pre`), so host arithmetic can be expressed without intermediate overflow.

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
  advancing to the exit without marking `incomplete`. Loops that cannot be summarized follow only
  the exit and mark the verdict `incomplete` (`"loop unroll bound reached"`).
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
and marked valid. Small sizes are preferred (1 MiB, 64 MiB, 1 GiB caps; Lean confirmation
`REPLAY_LIMIT` allows up to 1 GiB). A witness whose path depends on buffer contents is never
DEFINITE in size mode, because the data was synthesised. Size mode splits on the feasible
threadgroup sizes (at most 256 of them, otherwise it does not split), which keeps `tg * T + lid`
linear. Before that it narrows the 64-bit host values: upper bounds are read off `pre`
(`n <= 6656`, `lx == 2*rows*n`, ...; `contractBounds` in `Symb/Sizes.lean`), all bounds are proved
together under `pre` with one checked proof, and each value below `2^k` becomes a `k`-bit input,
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

In `lean/AIRLean/Native/Pipeline.lean`, `--symbolic` checks each distinct launch signature (with
linked/visible functions and dynamic libraries included when present) after stage B succeeds
(not `unsupported` or `error`) without running all threadgroups (`run < total`); it receives the
inputs stage A reconstructed, so more snapshots are valid and more addresses resolve to recorded
data. Pipeline `--symbolic` emits only DEFINITE findings (omitting unconfirmed symbolic SUSPECT
hits). Its findings carry `details["source"] == "symb"` and `details["symb_verdict"]` (the launch's
verdict); DEFINITE ones carry `details["symbcheck"]` (Lean's answer): Lean is the only decider of
a stage C DEFINITE. `symb` findings merge with stage B's findings of the same kind, kernel and
line. A failure of the stage, or a missing or stale `airlean-bin`, is a tool failure (exit 4).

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
$ airlean prove docs/examples/add.metal docs/examples/add.spec
PROVED: add (examples/add.metal, docs/examples/add.spec)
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
| `--equiv-tier {bit-exact,ideal-real}` | Equivalence tier for `--equiv` (bit-exact IEEE bytes vs ideal-real equivalence) |
| `--kernel2 NAME` | Entry function name in `--equiv KERNEL2.metal` (defaults to the spec's `kernel` name) |
| `--uncompared NAME` | Buffer excluded from `--equiv` output comparison (repeatable) |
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

See [docs/examples/add.metal](examples/add.metal) and [docs/examples/add.spec](examples/add.spec) for a complete runnable spec (bounds-checked `add`).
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

## Static 32-bit address-overflow analysis (`airlean-bin overflowcheck`)

`airlean-bin overflowcheck` (`lean/Cmd/OverflowCheck.lean`, `lean/AIRLean/Overflow/`) looks for
address computations (GEP indices and pointer offsets) done in 32-bit (or narrower) integers that
can wrap while the exact address is still inside a buffer. For each such access it reports the
smallest buffer it found that makes the wrap happen, and the argument, thread-id and loop values
that get there. It needs no GPU run and no large allocation.

Tiers:
- A wrap that Lean finds in a thread of a recorded launch is **DEFINITE** ("Lean decides" below).
- A report of the search is **SUSPECT**: a lead for a reproduction, never a bug by itself.
  Whether the host ever passes such sizes is outside the kernel.

```bash
# Invoke the compiled Lean overflow decider over JSON-lines stdin/stdout:
lake exe airlean-bin overflowcheck < request.jsonl
```

Inputs (in JSON requests to `airlean-bin overflowcheck` or via native CLI checks):
- **`.ll` files** (compile with `-gline-tables-only` to get `file:line` for both the access and
  the wrapping operation),
- **metallib functions** extracted to AIR `.ll`, and
- **recorded launches** (specialising function constants and recorded `setBytes` values, and
  running recorded-launch DEFINITE checks on corner threads).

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
`lean/Cmd/OverflowCheck.lean` reads each request's `.ll`, recorded launch, and function constants,
and emits structured JSON verdicts. For each access:

1. **Clean.** An interval analysis with a checked certificate. An access it proves clean (no
   narrow value on the offset's computation wraps, under the realism assumptions below) is not
   searched (`clean_sound`, `acc_exact`).
2. **DEFINITE.** With a recording, the corner threads of the recorded launch run in the Lean
   model. A wrap there that reads no loaded data (nor a function constant or argument the
   recording has no value for), stays inside a buffer of at most `cap` bytes and passes no
   `nsw`/`nuw` operation is printed as **DEFINITE overflow** (`run_sound`, `definite_sound`).
   A wrap on an `nsw`/`nuw` operation is undefined behaviour, which the compiler may evaluate in
   64 bits, so it is never DEFINITE.
3. **MAYWRAP.** Every other access is searched for a SUSPECT report (next section). So is every
   access of a kernel the interval analysis cannot analyse (the summary counts those kernels).
   A kernel Lean's AIR parser rejects is not searched: it is reported with an error, as not
   analysed.

The search also runs in `overflowcheck` (`lean/AIRLean/Overflow/Search.lean`; terms in
`Term.lean`, the checked solver calls in `Solve.lean`). `lean/CmdTest/NativeSuite*.lean` and
`tests/fixtures/lean_answers/overflow.json` pin its queries and reports against frozen Lean answers.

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

`tests/kernels/overflow_cases.metal` and `lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test
native-suite`) pin the behaviour: flagged 32-bit products, unflagged 64-bit and bounded products,
accumulators, the negative-constant mask, the per-kernel work budget, and independence from earlier
kernels.

### Confirming reports on the GPU: the large-stride family

To turn SUSPECT 32-bit overflow leads into CONFIRMED findings via Lean's `verdictcheck` `observed`
(`large-stride` / `ggml` rules in `lean/AIRLean/Verdict/Observed.lean`), confirmation pairs a
trigger stride with an in-bounds control on the real GPU:

1. **Stride from the tile shape.** The wrapping term is `mult * L` for a row, sequence, head or
   batch stride L, where `mult` is the largest in-tile or per-step multiplier of the kernel (for
   example 31 for the last row of a 32-row tile). The trigger L is the smallest multiple of the
   alignment with `mult * L > INT32_MAX` (or `UINT32_MAX`); the control L is the largest with
   `mult * L + width - 1 <= limit`.
2. **View, not copy.** A strided view (e.g. `mx.as_strided`) of a zero buffer of about 1.5–4.4 GiB,
   filled by lazy slice updates so the peak is one buffer. Only the rows the view touches hold data.
3. **Exact reference.** Small integers or 0/1 data and analytic results, so the check is exact.
4. **Tiering.** CONFIRMED needs a wrong trigger, an exact control, an exact CPU stream or small
   contiguous copy, the same wrong positions in a second fresh process and, when the wrapped
   address lands inside the buffer (in front of the view), an exact run with the right values
   written there (landing proof). Anything else is SUSPECT.

Similarly, for large-offset ggml Metal ops whose byte offsets cross 2^31 and 2^32 (strided views
and offset views into a sparse base buffer, or dense tensors past 4 GiB), each trigger is paired
with a control below 2^31 and confirmed only when the control matches the CPU reference.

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
zero `lake env lean --stdin` in production; `lean/Cmd/WaveCheck.lean`):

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
- **Batch-size invariance (`airlean check-batch-invariant`):** `Prove/BatchInv.lean`
  (`wavecheck batch_inv`, orchestrated by `lean/Cmd/NativeChecks.lean`) checks whether `B=1` vs
  `B=K` recordings switch PSOs, change threadgroup sizes, or scale grids non-linearly, and
  verifies bit-exact ordered reduction tree congruence.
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

---

## Finding tiers and false-positive rules

AIRLean's first rule is a policy of **no false positives by design** (hardware-measured rules are
unlocked per build via declarative profiles in `airlean/profiles/*.json` — currently 8 committed
profiles: 4 full 9/9 profiles on Apple M4 Pro / macOS 27.2, two Apple M5 Pro / macOS 27.3 builds
`26c62`/`26c91`, and Apple M6 / macOS 27.2, plus 4 partial 7/9 profiles on Apple M1 and M2 /
macOS 26.7 & 27.2, see
[compat.md](compat.md#tested-hardware-profiles); verdicts still rest on the trust base: recorder,
AIR parser, Lean runtime, unverified observation inputs for GPU-observed rules, and measured
hardware facts). When it
cannot be sure that a finding is a bug, it reports it as SUSPECT. This page says
what each tier means, what to do with a finding, which rules decide the tiers, and how to report
a false positive.

- [Tiers](#tiers) and [What to do with a finding](#what-to-do-with-a-finding)
- [Silent undefined behaviour](#silent-undefined-behaviour) and [SUSPECT by design](#suspect-by-design)
- [Tier guards](#tier-guards), [Rule ids](#rule-ids), [Preview gate](#preview-gate), and [Rules that prevent false positives](#rules-that-prevent-false-positives)
- Checkers and modes: [Inter-dispatch](#inter-dispatch-findings), [Metal API](#metal-api-findings-preview), [Non-termination](#non-termination-preview), [Precision](#precision-analyze---precision), [Neighbour-fill](#neighbour-fill-confirmation), [SUSPECT auto-triage](#suspect-auto-triage---triage)
- Special cases: [Apple code](#apple-code), [Linked and stitched functions](#linked-and-stitched-functions), [Live validation](#live-validation)
- Reporting and verification: [Known-bug labels](#known-bug-labels), [Grouping](#grouping), [Witness certificates](#witness-certificates---witness-dir-airlean-verify)
- Numeric oracles: [Fuzzer CONFIRMED conditions](#fuzzer-confirmed-conditions), [Tolerances](#tolerances-of-the-numeric-oracles)
- [False-positive reports](#false-positive-reports) and [Confirming a new finding](#confirming-a-new-finding)

### Tiers

| Tier | Meaning |
|---|---|
| CONFIRMED | The real GPU showed it, under the rule of the producer that reported it ([Tier guards](#tier-guards)). Examples: the shader validation layer reported the out-of-bounds access while the replay ran on exactly the inputs of the real run; a kernel without atomics (with exact inputs, no OOB in validation replay, and no pointer fixups) gave different outputs on identical inputs; the GPU's result differs from the exact result (or format-signature / merged-load rule) of the same AIR; the [fuzzer conditions](#fuzzer-confirmed-conditions) all hold. |
| DEFINITE | Undefined behaviour on the recorded launch with its real inputs: stage B (the Lean evaluator) found a concrete path to it, and no generated (guessed) data takes part in any address, branch condition or divisor on that path (and, when a launch reads generated bytes, the finding survives multi-fill re-runs). The rule-based checkers (symbolic stage C, inter-dispatch ordering, Metal API rules, the float-CAS lint, the launch check) also report DEFINITE, each under its own rule. |
| SUSPECT | Everything else: the finding depends on generated data, on the schedule, on hardware behaviour that is not guaranteed, or on something AIRLean cannot check. SUSPECT findings are leads, not bugs. |

A finding keeps CONFIRMED or DEFINITE only when a Lean checker decided it ([Tier
guards](#tier-guards)); otherwise it is SUSPECT with `details.lean` =
`no checker: <why>`. Some findings stay SUSPECT whatever the evidence: [SUSPECT by
design](#suspect-by-design).

Only CONFIRMED and DEFINITE findings fail the run by default: they are printed by default and
give exit status 1 ([usage.md#exit-codes](usage.md#exit-codes); `--fail-on` chooses the tiers).
Findings labelled `documented behaviour` still keep their tier and exit 1 unless suppressed (only
their label and advice change to note documented library behaviour rather than a library bug).
SUSPECT findings are printed with `--all`.

### What to do with a finding

Every report entry ends with a "what to do" line (`advice` in
[lean/AIRLean/Verdict/Guards.lean](../lean/AIRLean/Verdict/Guards.lean)). For your own kernel, and when the owner is not
known, it is the line for the finding's kind (`ADVICE`; every kind has one). When the owner
label names a library, code a library generated or an Apple framework, it says instead to
upgrade or to report upstream (to Apple for Apple code) and links this section. The kinds whose
advice holds for any owner keep their own line (`internal-invariant`, `gpu-interp-mismatch`,
`unresolved-pointer`, and `dispatch-race`, whose launches the program's own host code may
order). Reports and the `--json` document link this file by its absolute path in the AIRLean
checkout (the repository's copy for an install without `docs/`).

| Tier | What to do |
|---|---|
| CONFIRMED | The GPU showed it. Fix the kernel or its launch and run the same command again: the finding must go away. |
| DEFINITE | Undefined behaviour on the recorded launch with the real inputs. It may show no symptom on this GPU ([Silent undefined behaviour](#silent-undefined-behaviour)); fix it all the same. |
| SUSPECT | Check first that it is real. `--triage` settles stage B's races and out-of-bounds accesses ([SUSPECT auto-triage](#suspect-auto-triage---triage)); for the others the message, `details` and the rules below say why it is SUSPECT. |
| `internal-invariant` | A bug in AIRLean, not in the program ([Tier guards](#tier-guards)): report it with the `--json` document. |

The owner label (`[library mlx 0.32.4]`, `[your kernel ...]`, `details.owner`;
[usage.md](usage.md)) says whose code it is. Fix your own kernels. For a library's kernel, or
code a library generated:

1. **Known already?** Check [bugs.md](bugs.md) (the bugs AIRLean found, with their upstream
   links) and the project's issues and pull requests. Re-run on the latest release, and on the
   main branch if you can: it may be fixed there. A finding in a kernel family with a known bug
   carries a `known bug:` line ([Known-bug labels](#known-bug-labels)).
2. **Reproduce it through the public API** in a fresh process ([Confirming a new
   finding](#confirming-a-new-finding)): a symptom (wrong values, a neighbouring array
   overwritten, nondeterminism), or say that it is silent.
3. **Follow the project's policy on AI-written reports.** MLX's issue templates ask the
   reporter to confirm that AI did not write the issue; llama.cpp rejects AI-only reports.
   Write the issue yourself. An out-of-bounds write reachable from ordinary API arguments may
   be a security issue: read the project's security policy first.
4. **File the facts and the repro, not the recording.** Library version, kernel, launch (grid,
   threadgroup size, buffer sizes), the finding as printed, the root cause if known, and the
   public-API repro. A recording holds the program's buffer contents.
5. **One issue per root cause.** One report entry is one root cause ([Grouping](#grouping));
   entries in different kernels can still share one, for example a host-side size computation.

### Silent undefined behaviour

The tier says how certain the undefined behaviour is, not whether it is visible. Undefined
behaviour per the Metal specification on the recorded path, with exact data, is DEFINITE even
when the output on this GPU is right: an uninitialised threadgroup read (M4 Pro reads 0, and the
message says so), or threads of one threadgroup waiting at different barriers. A GPU
observation makes a finding CONFIRMED whether or not the output changes: a read past a buffer
that the validation layer reports is CONFIRMED even when the output is correct. Another chip,
OS build or compiler version may turn such a bug into wrong results; note that the bug is
**silent** when reporting it.

One kind of silent undefined behaviour stays SUSPECT: threads that return before a barrier the
rest of their threadgroup executes (`barrier-divergence`). Exited threads do not block a barrier
on Apple GPUs, so the barrier completes there.

### SUSPECT by design

Some findings stay SUSPECT however good the evidence of the run, because neither the hardware
nor the Metal specification promises the outcome the finding would claim, or because a claim
would rest on something AIRLean cannot check. These are not gaps to close. [lean.md](lean.md)
("SUSPECT by design") has the Lean rule behind each.

| Class | Why it stays SUSPECT |
|---|---|
| Apple code (MPS, MPSGraph) | No source and no root cause; the AIR model is not checked against Apple's compiler; a replay cannot tell a fault from a contract of Apple's code. Capped in Lean (`lean/AIRLean/Verdict/Guards.lean`, [Apple code](#apple-code)) |
| A value from an approximate operation in an address, branch or divisor | The GPU's result is not known bit for bit: fast-math operations, `air.dot`, half division, and every math function without a measured table (precise fp32 `exp`, `log`, `sin`, `cos`, `tan`, `tanh`, `pow`: no table model fits them). The measured tables, the reciprocal table, and `lean/AIRLean/Sem/SpecUlp.lean`'s sound ULP intervals for ordered comparisons and integer conversions make some of them exact ("Approximate values are taint" under [Rules that prevent false positives](#rules-that-prevent-false-positives)) |
| A fault whose address or condition rests on memory read after an out-of-bounds store | The hardware may turn the store into a write to a neighbouring buffer, or to the bytes read later ([apple-gpu.md](apple-gpu.md) 3.1). The witness replay drops the store and makes every later load unknown: a fault reached before the store, or one that rests on no loaded value, is still confirmed |
| A spin-wait released only by a later threadgroup | Metal gives no forward-progress guarantee across threadgroups; with room for one resident threadgroup the flag is never set, and the recording does not say how many fit. Reported as `occupancy-hang`; a finding past such a spin is "cannot check" in the replay. A release by an earlier threadgroup is replayed (up to 1,024 of them) |
| Schedule-dependent values | The value a contended atomic returns, a write/write of identical bytes, conflicts inside one SIMD group, threads returning before a barrier: other schedules give other outcomes, or the GPU completes what the specification calls undefined ([rules below](#rules-that-prevent-false-positives)) |
| Data-only integer overflow, garbage times an exact zero, constant fill operands of inactive lanes | The hardware wraps, or the result does not depend on the garbage ([rules below](#rules-that-prevent-false-positives)) |
| A texture fault; a value read from a texture other than an in-bounds texel of a read-only texture made from a bound buffer | An out-of-range texture access is defined (MSL 2.2), so no texture fault is ever claimed; other texels, `sample` and `gather` are unknown values |
| `precision-loss` | The shadow-precision mode reports leads only |
| A DEFINITE from GPU observations (stage A, stage D, live validation) | An observation can only make a finding CONFIRMED |

Not by design: these are SUSPECT until the missing checker exists ([lean.md](lean.md), "Not
done"):

| Class | Why it is SUSPECT now |
|---|---|
| A stage B finding of a rule `airlean-check` does not replay | Only the 22 replayable rules handled by `lean/Cmd/AirCheck.lean` and `lean/AIRLean/Check/Replay.lean` are replayed (faults, memory and texture races, barrier and `simdgroup_barrier` divergence, misaligned accesses, inactive-lane/uninit/stale uses, tensor-op scope/uniform checks, `non-resident`, and `infinite-loop`); any other rule ends SUSPECT, with the tier it had in `details.lean_tier` |
| A fault that rests on a fast fp32 division (off index paths, or without a verified FTZ `--rcp` table) | Witness replay (`airlean-check`) accepts `--rcp` on verified `allows_measured_tags=True, fp32_ftz=True` profiles (marking computed-divisor index-path fast fp32 divisions exact and tagging `details.math_tables = True`); off index paths, without `--rcp`, or on unverified/non-FTZ profiles it stays unknown/SUSPECT |
| A race in a kernel with fences or ordered (non-relaxed) atomics when incomplete/truncated/ordered | `airlean-check` judges fence and ordered-atomic races via `Check/SyncRace.lean` (`judgeSync`, certified non-reachability `checkCutB`) on complete, exact, untruncated runs; runs that stop early, truncate the sync trace (`traceCap`), have tainted control before a fence, or are ordered/unconfirmed stay "cannot check" / SUSPECT |
| A finding in a launch that writes a texture made from a buffer it reaches | The witness replay does not model the texture's writes to that buffer: "cannot check" |
| A value-dependent `simdgroup_matrix` claim | The witness replay and the taint monitor compute the products only with the measured tables (`--math`); without them (no `airlean setup` on this GPU) a product is unknown |
| A replay past its limits | More than 2,000,000 steps in a thread, calls nested deeper than 256, more than 1,024 earlier threadgroups to release a spin, or exceeding `maxBytes` / `moveCap` / `traceCap` (configurable via `airlean verify --max-*` or `AIRLEAN_REPLAY_MAX_*`): "cannot check (limit: ...)" |

### Tier guards

Every CONFIRMED or DEFINITE finding must carry the evidence that the rule of its producer
(`details["source"]`, `sem` when absent) asks for. The rules are Lean's: `lake exe airlean-bin verdictcheck`
decides them (`lean/AIRLean/Verdict/Guards.lean`, `lean/Cmd/VerdictCheck.lean`, [lean.md](lean.md));
there is no Python form of them. The guards run across every stage and final merge in
`lean/AIRLean/Native/Pipeline.lean` and `lean/Cmd/NativeChecks.lean`, so every entry point passes
through them. A finding that breaks its rule is a bug in AIRLean: it becomes SUSPECT
`internal-invariant` (the original kind and tier in `details`, counted in the stats as
`internal-invariant`); under pytest it raises `TierInvariantError`. A producer without a rule
cannot report above SUSPECT. Without a built, current `verdictcheck` (`airlean setup --lean`), or
when it fails, the run stops with exit 4. A finding that passes the tier guards says
`details.verdict = "lean"` and carries a trust record from `verdictcheck` (`details.trust`). At
the end of every pipeline run and standalone command, `verdictcheck` verifies every CONFIRMED or
DEFINITE finding against the per-run Lean seal log (`AIRLEAN_SEAL_LOG`,
`lean/AIRLean/Verdict/Seal.lean`, `lean/AIRLean/Rec/DeciderCert.lean`), exiting 4 if any lacks a
matching seal record. On builds `(GPU family, macOS major.minor, OS build, chip)` without a
matching hardware profile in `airlean/profiles/` (or on a partial profile that has not verified
that evidence), findings resting on `measuredRules`, `measuredSources` (`diffexec`, `fuzz`,
`op-cpu-check`), or `measured` / `math_tables` tags are capped at SUSPECT by `hwGate`
(`Verdict/HwProfiles.lean`; `details.untested_hardware`, `details.untested_tier`); specification-only
findings keep their tier. The preview gate, the known-bug labels and the tiers of stages A and D
are decided by `verdictcheck` too.

One rule applies before the producer's: a CONFIRMED or DEFINITE finding about Apple code
(`details.apple_code`, or code from a library under `/System/`) breaks the guard. Apple code is
capped at SUSPECT before that ([Apple code](#apple-code)).

| Producer (`source`) | Kinds and tiers | Evidence checked |
|---|---|---|
| `sem` (stage B) | any kind, DEFINITE | the pipeline is modelled (`notInterpreted` in `Guards.lean` rejects `(unsupported)` origin words other than `textures-bound(unsupported)` and `raytracing(unsupported)`; complete `function-table(unsupported)` rewrites to `function-table`); an out-of-bounds access lies outside its allocation (`offset`, `bytes`, `size`), the allocation is dead, or the rule is `constant-write`; a race has a second, different thread; `non-resident` is never above SUSPECT from this producer (promoted by `api-residency`) |
| `sem`, `symb` | `oob-read` / `oob-write`, CONFIRMED | `inputs_exact`, and a GPU validation replay (`observed` = `gpu-validation`) or a neighbour fill that saw the access (`observed` = `neighbour-fill`, `fill.observed`) |
| `symb` (stage C) | any kind, DEFINITE | stage B's evaluator reports the finding on a witness threadgroup (`witness_tg`, `symb_condition`), and the `sem` rule |
| `lint` | `float-cas-compare`, DEFINITE | the compare-exchange line and the `fcmp` predicate |
| `launch` (`check_launch`) | `launch-limit`, DEFINITE | the recorded grid (`grid`, `tpt`, `kind`) has an axis of 2^32 or more threads on which fewer threadgroups execute than are launched, and `threadgroups_executed` / `threadgroups_launched` are those counts |
| `tensor-op` | `launch-limit`, DEFINITE; any other kind as `sem` | a Metal 4 tensor op (`matmul2d` including Xcode 27.3 `_v3`, `convolution2d`, plus slices and element pointers; `Sem/Tensor.lean` & `Sem/TensorProof.lean`) built for `execution_simdgroups<N>` (`scope_simdgroups`) run in threadgroups of another number of SIMD-groups (`launch_simdgroups`), and the `sem` rule. Every other stage B finding of a launch that runs tensor operations has this source too |
| `hazard-launch` | `launch-limit`, DEFINITE / CONFIRMED | threads per threadgroup above `maxTotalThreadsPerThreadgroup` or 1024; CONFIRMED also needs `replay_skipped`. Threadgroup memory (static + dynamic) above the hardware profile's verified working ceiling (`tg_limit`: 48 KiB on M1/M2, 64 KiB on M4 Pro / M5 Pro / M6): DEFINITE only |
| `hazard` | `dispatch-race`, DEFINITE / CONFIRMED | the relation was observed unordered on M4 Pro in one of the conflict's directions (Lean's `HazardRules.measured`), matching `details.rule` (`dispatch-race` when RAW is present, `dispatch-race-war-waw` when only WAR/WAW), conflicting bytes, two different operations; CONFIRMED also needs a pair replay (`replay.status == "ok"`) that differs from a stable serialised run |
| `hazard-sem` (preview) | `race`, DEFINITE | the `sem` rule; the run did not read generated bytes |
| `hazard-gpu-error` | `gpu-error`, CONFIRMED | a program-caused error code and later GPU work on the failed command buffer's buffers |
| `hazard-host` (preview) | `host-race`, DEFINITE | a CPU read of a byte the GPU writes (`cpu`, `gpu`), with the command buffer in flight at the trap (`status` Committed or Scheduled) |
| `hazard-unwritten` (preview) | `unwritten-read`, DEFINITE | unwritten bytes (`bytes`) and their use (`use`); the reader is another launch than the producer |
| `gpu-validation` (stage A) | `oob-read` / `oob-write` / `stack-overflow` / `misaligned`, CONFIRMED | `Guards.lean` (`gpuValidationRule`) checks `oob-read`/`oob-write`/`stack-overflow`/`misaligned`, `CONFIRMED`, `inputs_exact`, and `raw`. Outside `Guards.lean`, `verdictcheck` (`StageA.validationTier` in `lean/AIRLean/Verdict/StageA.lean`) enforces the additional Stage A checks and demotes to SUSPECT: a message that names another shader function (compute/kernel/vertex/fragment/mesh/object, or a function not belonging to the replayed render pipeline — a late report of a warm worker's previous replay); a message that may be a late report of an earlier replay of the same kernel and that a fresh process does not repeat; an access reported by GPU address when the kernel can load pointers from memory or `may_form_pointers` is unknown (`none`); a replay that rewrote a pointer fixup that may be data. The replay (`lean/ffi/metal_host.m`) rewrites only the fixups stage B applies, so two `uint32` indices that happen to equal a GPU address stay indices. `maxCallStackDepth` and buffer offsets are recorded and restored faithfully on replay, so shader-validation stack overflows and Metal 4 tensor alignment errors are CONFIRMED under the same rules |
| `gpu-nondeterminism` (stage A) | `race`, CONFIRMED | `Guards.lean` (`gpuNondeterminismRule`) checks `race`, `CONFIRMED`, `inputs_exact`, and `buffers` (the buffers that differed across replays, not counting the stored pointers the replay rewrites). Outside `Guards.lean`, `verdictcheck` (`StageA.nondetTier` in `lean/AIRLean/Verdict/StageA.lean`) also requires `atomics == some false`, no out-of-bounds access in the validation replay (stray loads and stores also make outputs differ: SUSPECT), and no pointer fixups |
| `diffexec` (stage D) | `gpu-interp-mismatch`, CONFIRMED | exact path without caps; or the format signature on every element (at least two on the approximate path) without a blocking cap (`interpreter findings`, `atomics`, `pointer fixups`, `tensor operations`); or a confirmed merged-load model |
| `diffexec` | `misaligned`, CONFIRMED | `observed` and the rounding of the merged-load model |
| `api-lifetime` (preview) | `use-after-free`, DEFINITE | a free (not a purgeable state) under an unretained command buffer that was committed, had a status below Completed and accesses the buffer (`accessed`); nothing signals and nothing was seen done (`signals`, `seen_later`), unless it was committed after the free (`committed_after_free`) |
| `api-concurrent` (preview) | `api-concurrent-use`, DEFINITE | two different, known thread ids |
| `api-validation` (preview) | the kind of a curated message, DEFINITE | a curated Metal API-validation message of that kind (`lean/AIRLean/Api/ApiRules.lean`, `apicheck`) |
| `api-residency` (preview) | `non-resident`, DEFINITE | an exact address (`exact_address`) and complete residency information (`residency_complete`, promoted by `apicheck` / `NativeChecks.lean`), witness-replayed by `airlean-check` |
| `precision` (preview) | `precision-loss`, SUSPECT only | none: the shadow-precision mode never reports above SUSPECT |
| `live-validation` (preview) | `oob-read` / `oob-write`, CONFIRMED | `Guards.lean` (`liveRule`) checks the first shader-validation report of the second run (`order` 0), OOB kind, and non-Apple code; code-uniqueness across both runs is decided by `verdictcheck` `live` (`Verdict/StageA.lean`) |
| `non-interference` | `outside-view-read`, CONFIRMED | `inputs_exact`, `differs` and `reps >= 3` (checked by `Observed.lean`), A/B/A/B outside-view fill stability (`abab_stable`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `layout-replay` | `layout-mismatch`, CONFIRMED | `exact_op`, no NaN/Inf inputs (`specials` false), `differs` and `reps >= 3` (checked by `Observed.lean`), A/B/A/B stability (`abab_stable`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `build-fail` | `kernel-build-failed`, DEFINITE | non-Apple library and caller (`apple` false: neither under `/System/` nor `/usr/lib/`) and program exit matching the recorded build error (`matched_exit`) |
| `op-cpu-check` | `numeric`, CONFIRMED | non-Apple code, a single bracketed dispatch (`dispatches_in_call` 1), 3/3 GPU reproduction (`reps` 3), CPU value within Lean bound (`cpu_within`), Lean `fuzzcheck` confirmation (`lean_confirmed`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `kernel-identity` | `kernel-identity-mismatch`, DEFINITE | non-Apple code, eager execution (`lazy` false), unambiguous mark bracket (`ambiguous` false), and exactly one bracketed dispatch (`dispatches_in_call` 1) |

**Which Lean checker decides.** A finding that passes its rule keeps CONFIRMED or DEFINITE only
when a Lean checker decided it (`lean/AIRLean/Verdict/Guards.lean` `leanGap`):

- a stage B finding (`sem`, `tensor-op`, `hazard-sem`, or `api-residency`): `airlean-check`
  (`lean/Cmd/AirCheck.lean`) replayed its witness and confirmed it (`details.lean` = `verified: ...`).
  It replays all 22 replayable rules: faults (`out-of-bounds`, `null-access`, `dead-object`,
  `constant-write`, `div-by-zero`, `sdiv-overflow`, `unreachable`, `poison-use`), races
  (`race-threadgroup`, `race-device`, `race-relaxed-flag`, `race-texture`), barrier divergence
  (`barrier-divergence`, `simdgroup-barrier-divergence`), misaligned accesses, uses of an
  inactive lane's, uninitialised or stale value, Metal 4 tensor-op execution-scope and
  uniform-entry violations (`tensor-op-scope`, `tensor-op-uniform`), `non-resident`, and
  `infinite-loop`. A stage B out-of-bounds access CONFIRMED by a GPU validation replay counts too;
- a stage C finding: `leaneval --symb` / `symbcheck` decided it (`details.symbcheck`);
- an inter-dispatch finding (`hazard`, `hazard-launch`, `hazard-gpu-error`, `hazard-host`,
  `hazard-unwritten`): `hazardcheck` decided its tier (`details.lean` = `hazardcheck`);
- a Metal API finding (`api-lifetime`, `api-concurrent`, `api-validation`): `apicheck` decided it
  (these three producers, along with `launch` below, rely on `verdictcheck` and the end-of-run seal
  log rather than a `details.lean` tag check in `lean_gap`);
- a float-CAS lint, build-fail, or kernel-identity finding (`lint`, `build-fail`,
  `kernel-identity`): `verdictcheck` verified it (`details.lean` = `verified: ...`);
- a launch-limit of the launch check (`launch`): `verdictcheck` recomputes the lost threadgroups
  from the grid;
- a finding CONFIRMED from a GPU observation (`gpu-validation`, `gpu-nondeterminism`, `diffexec`,
  `live-validation`, `non-interference`, `layout-replay`, `op-cpu-check`, plus validation and
  neighbour-fill promotions): `verdictcheck` decided its rule. The 15 observation-based CONFIRMED
  paths in `lean/AIRLean/Verdict/Observed.lean` (`gpu-error`, `worker-crash`, `metamorphic`,
  `boundary-rows`, `large-stride`, `large-tensor`, `ggml`, `fuzz`, `harness`, `call-order`,
  `non-interference`, `layout-replay`, `random-invariant`, `ggml-exact`, and `fused-dag`) are
  decided by `verdictcheck` from those observations.

Finding kinds (`airlean/analyze.py` `KINDS`) also include `inactive-lane-read`, `int-overflow`,
`nan-introduced`, `output-not-written`, `stack-overflow`, `undef-use`, `uninit-read`,
`gpu-validation`, and `unsupported` (used for unsupported-construct records rather than bug
findings) alongside the kinds listed in the tables above.

Every other CONFIRMED or DEFINITE finding becomes SUSPECT with `details.lean` =
`no checker: <why>` and its old tier in `details.lean_tier` (counted as `lean:no checker`).
That covers single findings a Lean checker did not confirm (for example a stage B finding
`airlean-check` could not replay, a stage C finding without `symbcheck`, or a DEFINITE from an
observation-only producer such as stage A, stage D or live validation). Tier-guard invariants are
tested in `lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test native-suite`, invoked by
`tests/test_airlean.py`).

On the known bugs, the full Lean re-check confirmed 68 of the 70 CONFIRMED or DEFINITE
findings again, refuted none, and left the controls clean; the other two are SUSPECT by design
([apple-gpu.md](apple-gpu.md#lean-re-check-of-the-known-findings)).

Every DEFINITE of stage B (and of stage C) names the rule it rests on in `details.rule`:
`out-of-bounds`, `race-threadgroup`, `poison-use`, `div-by-zero`, ... The launch checks,
`hazard` and stage D do the same for their DEFINITE and CONFIRMED findings (`grid-axis-wrap`,
`launch-threads`, `launch-tg-memory`, `dispatch-race`, `gpu-error`, `gpu-interp-mismatch`,
`format-signature`, `misaligned-merged-load`); the ids are listed under [Rule ids](#rule-ids).

#### Rule ids

The ids and their basis (LLVM LangRef, MSL, an M4 Pro measurement, a Lean theorem) are Lean's
table `ruleIds` ([lean/AIRLean/Verdict/RuleIds.lean](../lean/AIRLean/Verdict/RuleIds.lean),
`verdictcheck` `tables`; checked in Lean by `AIRLean.Sem.RuleIdsCited` and `airlean-test native-suite`):

| Rule id | Basis |
|---|---|
| `out-of-bounds` | LangRef load/store/memcpy: an access outside the object it is based on is UB |
| `null-access` | LangRef: an access through a null or invalid pointer is UB |
| `gep-roundtrip` | LangRef getelementptr inbounds: a pointer outside its object is poison, also when later arithmetic brings it back (SUSPECT only: the access is in bounds) |
| `dead-object` | LangRef llvm.lifetime.end: an access outside the object's lifetime is UB |
| `constant-write` | MSL 4.1 constant address space: writing to read-only constant memory is UB |
| `misaligned` | LangRef load/store: an address below the stated `align` is UB |
| `race-threadgroup` | MSL memory model: conflicting non-atomic accesses of one threadgroup with no barrier in between (race-free epochs are schedule independent: lean/AIRLean/Model/Epoch.lean) |
| `race-device` | MSL memory model: conflicting non-atomic accesses of different threadgroups with no happens-before order (release/acquire atomics or fences) |
| `race-relaxed-flag` | MSL memory model: relaxed atomics do not order plain accesses; weak message passing MEASURED on M4 Pro (docs/apple-gpu.md 2) |
| `race-texture` | MSL memory model: conflicting texture accesses of one threadgroup at the same texel with no mem_texture barrier in between (MSL 6.10.1) |
| `barrier-divergence` | MSL threadgroup_barrier: every thread of the threadgroup must execute the same barrier (lean/AIRLean/Model/Barriers.lean) |
| `simdgroup-barrier-divergence` | MSL simdgroup_barrier: every lane of a SIMD-group must execute the same simdgroup_barrier (MSL 6.10.1) |
| `poison-use` | LangRef poison (nsw/nuw/exact, shift >= width, fptoi out of range, undef): UB as an address, a branch condition or a divisor |
| `uninit-use` | LangRef: uninitialised memory reads as undef; UB as an address, a branch condition or a divisor |
| `inactive-lane-use` | MSL SIMD-group functions: a value read from an inactive lane is undefined; used as an address, a branch condition or a divisor |
| `stale-tensor-use` | a read past the bound tensor's storage (garbage, not the program's data) used as an address, a branch condition, a divisor or a store into a tensor (docs/analyses.md, oob-tensor) |
| `div-by-zero` | LangRef udiv/sdiv/urem/srem: a zero divisor is immediate UB |
| `sdiv-overflow` | LangRef sdiv/srem: INT_MIN / -1 is immediate UB |
| `unreachable` | LangRef unreachable: executing it is UB |
| `non-resident` | Metal: a resource a kernel reaches only through a GPU address must be made resident (useResource, useHeap or a residency set) for the pass that uses it |
| `infinite-loop` | the thread's registers repeat at a block entry while the loop reads only memory no thread writes, so it never exits; without side effects such a loop is also UB (LangRef mustprogress) |
| `tensor-op-scope` | MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): UB when the SIMD-groups dispatched do not match the tensor operation's execution_simdgroups<N> |
| `tensor-op-uniform` | MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): every thread of a tensor operation's execution scope must enter the run |
| `grid-axis-wrap` | MEASURED on M4 Pro: the thread count along a grid axis wraps modulo 2^32 and the other threadgroups never run, with no error (docs/apple-gpu.md 6) |
| `launch-threads` | MEASURED on M4 Pro: a launch with more threads per threadgroup than the pipeline or device allows is skipped silently (docs/apple-gpu.md 6) |
| `launch-tg-memory` | MEASURED on M4 Pro: threadgroup memory past 64 KiB is not kept, with no error (docs/apple-gpu.md 6) |
| `dispatch-race` | Metal command ordering: two GPU operations with no barrier, fence, event, tracked-resource or host order between them; a conflicting byte whose value differs, in a (relation, direction) MEASURED to overlap on M4 Pro (docs/apple-gpu.md 6) |
| `dispatch-race-war-waw` | dispatch-race whose differing bytes are write-after-read or write-after-write only (MEASURED on M4 Pro; preview; review target 1.1.0) |
| `host-race` | Metal: the CPU may read a buffer's contents only after the command buffers that write it complete; a DEFINITE read gets a known value that the in-flight dispatch then changes (preview; review target 1.1.0) |
| `unwritten-read` | MLX: mx.fast.metal_kernel outputs are uninitialised without init_value (CustomKernel::eval_gpu allocates them, never from an input); a read of bytes the kernel did not write gets an earlier array's data (LangRef: uninitialised memory reads as undef; preview; review target 1.1.0) |
| `gpu-error` | Metal: the command buffer ended with MTLCommandBufferStatusError and a program-caused error code, and the program then used its buffers |
| `gpu-interp-mismatch` | MEASURED on M4 Pro: the GPU's result, the same in every run, differs from the Lean evaluator (which models M4 Pro float rounding, flush and math tables) on the same AIR with exact inputs |
| `format-signature` | MEASURED on M4 Pro: the stored bits are the other 16-bit float format's encoding of the expected value, as when a float to bfloat conversion stores half bits (docs/apple-gpu.md 4.8) |
| `misaligned-merged-load` | MEASURED on M4 Pro: the GPU output is what merged misaligned loads give (docs/apple-gpu.md 3.4) |

### Preview gate

A new finding kind, a new producer (`details["source"]`) or a new DEFINITE rule
(`details["rule"]`, for example `dispatch-race-war-waw`: dispatch races whose differing bytes
are write-after-read or write-after-write only) starts in preview. It is listed in the preview
table (`previewTable` in `lean/AIRLean/Verdict/Guards.lean`) with the pre-1.0 development series
(`0.1.0`, corresponding to the untagged `0.1.0b1` line) that added it. Without `--preview` its
CONFIRMED and DEFINITE findings become SUSPECT; the tier they had is kept in
`details.preview_tier`, and every finding of a preview checker has `details.preview` set. The
gate runs on the final list of every pipeline run in `lean/AIRLean/Native/Pipeline.lean` via
`verdictcheck`. Fuzz oracles that write their own records apply it themselves when gated.

A checker that only promotes findings is listed by its `details["observed"]`. Without
`--preview` its findings fall back to the tier they had before it (`details.promoted_from`), not
to SUSPECT, unless another part of the finding (producer, kind, rule or path `details["via"]`)
is in preview too.

A checker leaves the preview table after it has shipped in one minor release with zero CONFIRMED or
DEFINITE findings on the controls (the regression controls and the benchmark's control cases) and no
false positives on at least one library test suite, measured with `--preview`. The release notes
say which checkers left preview, since their findings can newly appear above SUSPECT. Tests:
`lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test native-suite`).

In preview now (`special-values` graduated after its rules moved into `fuzzcheck`,
`boundary-rows` graduated after its rules were verified in `verdictcheck`, and `tensor-op`
graduated after `airlean-check` witness replay verified its rules with zero false positives; the
remaining 14 entries stay gated at `SUSPECT` by default until they complete a
`1.x` minor release cycle with zero CONFIRMED/DEFINITE findings on controls and no false positives on
a library suite under `--preview`):

| Entry | Since | Review target | What |
|---|---|---|---|
| `hazard-sem` | 0.1.0 | 1.1.0 | `race` findings of the inter-dispatch all-threadgroup access-set runs |
| `dispatch-race-war-waw` | 0.1.0 | 1.1.0 | the rule above |
| `neighbour-fill` | 0.1.0 | 1.1.0 | [Neighbour-fill confirmation](#neighbour-fill-confirmation) |
| `host-race` | 0.1.0 | 1.1.0 | [Inter-dispatch findings](#inter-dispatch-findings) |
| `hazard-unwritten` | 0.1.0 | 1.1.0 | the `unwritten-read` check |
| `oob-annotated` | 0.1.0 | 1.1.0 | reads past a byte range the program declared |
| `api-lifetime`, `api-concurrent`, `api-validation` | 0.1.0 | 1.1.0 | [Metal API findings](#metal-api-findings-preview) |
| `non-resident` | 0.1.0 | 1.1.0 | the residency check |
| `infinite-loop` | 0.1.0 | 1.1.0 | proven non-termination |
| `precision` | 0.1.0 | 1.1.0 | the shadow-precision mode (SUSPECT only in any case) |
| `linked-pipeline` | 0.1.0 | 1.1.0 | a path (`details["via"]`): findings of rebuilt or joined pipelines with linked functions |
| `live-validation` | 0.1.0 | 1.1.0 | [Live validation](#live-validation) |

### Rules that prevent false positives

Each rule comes from a real case and is enforced in Lean (`lean/AIRLean/`) with regression tests
in `lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test native-suite`, invoked by
`tests/test_airlean.py`) and `tests/test_airlean.py`.
When you find a new false-positive pattern, fix the evaluator or the tiering rule (never filter
by kernel name), and add it to this table, to [bugs.md](bugs.md) section C, and to the
tests. Throughout the tables below, hardware measurements labelled "M4 Pro" originate from the
M4 Pro reference study and are gated per build by the 8 committed hardware profiles in
`airlean/profiles/*.json` (4 full 9/9 profiles on Apple M4 Pro, M5 Pro `26c62`/`26c91`, and M6;
4 partial 7/9 profiles on Apple M1 and M2 — see [compat.md](compat.md#tested-hardware-profiles));
unverified rules or builds without a matching profile are capped at `SUSPECT` by `hwGate`.

| Rule | Why (the case it came from) |
|---|---|
| A GPU validation error is CONFIRMED only if the replay inputs were exact | Replaying a dispatch from an invalid snapshot made MLX's merge sort read threadgroup memory out of bounds with indices the real run never computed. |
| Same-value write/write is harmless | MLX FFT clamps out-of-range indices to the last element, so surplus threads rewrite the same value. |
| Write/write where every thread's *last* value is equal is harmless | PyTorch's int8 matmul epilogue zeroes a row, then writes the scale to the diagonal. The hardware keeps the order of one thread's writes to one location, so the result does not depend on the schedule. Decided at the end of the barrier interval. |
| Device buffers are modelled as the whole MTLBuffer | MLX negative-stride views bind the last element and read backwards. |
| Old AIR `[[threadgroup(n)]]` arguments are threadgroup memory | AIR 2.6 (Metal 3.1) encodes them as `air.buffer` in address space 3; read as a device buffer, the shared scratch aliased the input matrix. |
| Only recorded launches are analysed | Threadgroup sizes the library never uses produce races by the hundred. |
| Poison is reported only where it is used | LLVM legally hoists `nsw` arithmetic whose result may be unused. |
| Data-only integer overflow is SUSPECT | `nsw`/`nuw` poison that only reaches a stored value wraps on the hardware (MLX int64 `sum` over extreme values). Overflow is DEFINITE only when it reaches an address, a branch or a divisor. |
| Garbage deciding a branch matters only if the branch can write device memory | MLX `contig_scan_inclusive_logaddexp` runs a SIMD scan over all 32 slots of a partly filled threadgroup array and discards the unused lanes. Uninitialised or inactive-lane values deciding a branch are reported only if the branch's region (up to the immediate post-dominator) may store to device memory, decided statically. |
| Taint follows implicit flows through memory | A dynamic taint misses memory a store on the untaken arm of a tainted branch would have written, and memory a store through a tainted address left alone. A tainted branch taints the may-write set of the region it controls, and a store through a tainted address taints the allocation its pointer is based on, also when the address left the allocation and the store is dropped. Exact byte ranges keep true DEFINITEs next to tainted stores. As an independent net, a DEFINITE from a launch with generated bytes must survive three other fills of them (multi-fill re-run). The rules are those of the Lean model `lean/AIRLean/Taint/TaintNIFull.lean` ([lean.md](lean.md)). |
| A read-modify-write keeps the old value's taint | PyTorch `cumsum_contig_decoupled_*` claims tile ids with `atomic_fetch_add` on a counter whose snapshot was invalid; an untainted new value made later threadgroups index memory with an exact-looking huge tile id. |
| A racing read matters only where its value is used | PyTorch `torch.fft.fftn` runs in place, and surplus threads read rows their owners write, with their own stores gated off. A plain load that races with an earlier write of another thread is SUSPECT until its value reaches an observable use (a device store, an address, a branch, a divisor), then DEFINITE; a finding that depends on that value is SUSPECT. A read that comes first in the evaluator's order stays DEFINITE. |
| Cross-threadgroup accesses ordered by release/acquire atomics or fences are not races | Device-wide synchronisation (decoupled look-back scans, "last block" reductions, split-K semaphores) would otherwise be DEFINITE races, because threadgroups run one after another in the evaluator. Happens-before is tracked with vector clocks: release/acq_rel/seq_cst atomics and fences of device or system scope with `mem_device` in their `mem_flags` order the plain accesses around them; orderings Metal does not guarantee (threadgroup scope, missing `mem_device`, `threadgroup_barrier(mem_device)` used as a fence, LLVM IR fences) give SUSPECT; plain data published by a *relaxed* flag with no fence is a race (rule `race-relaxed-flag`; weak outcomes measured on M4 Pro, [apple-gpu.md](apple-gpu.md) 2). |
| A threadgroup waiting for a later threadgroup is SUSPECT `occupancy-hang`, not a race or a hang | Threadgroups run in index order in the evaluator. A thread that keeps reading the same value of an atomic, coherent or volatile location yields; when nothing in its threadgroup can change the location the threadgroup is parked and the next ones run. If a later threadgroup releases it, the kernel depends on co-residency ([apple-gpu.md](apple-gpu.md) 1.3). A spin on a location nothing in the dispatch writes (MLX `fence_wait`, written by the host) is SUSPECT `nonterminating` after a short budget. |
| Approximate values are taint | Fast-math division (`fdiv` with `fast`/`arcp`, computed as `a * rcp(b)` on the GPU, up to 1.74 ulp), `air.fast_*`, every transcendental (precise variants too: they are not correctly rounded on the GPU) and `air.dot`; also two Apple back-end deviations measured on M4 Pro ([apple-gpu.md](apple-gpu.md) 4.1): fp32 precise sqrt, rsqrt and 1/x of a half converted to float, and the half conversion of a min / max / clamp upper bound / select with a float constant half cannot represent. A finding whose address, branch or divisor depends on such a value is SUSPECT; data-only dependence is unaffected. Exact: + - * (fp32, half, bfloat), fma, sqrt/rsqrt/divide in precise form, min/max, abs, copysign, rounding functions, conversions. Two measured exceptions make an approximate operation exact on a GPU whose tables were measured ([apple-gpu.md](apple-gpu.md) 4.6): the math functions of the measured tables (`airlean setup`, [usage.md](usage.md#airlean-setup)) wherever the compiler cannot rewrite the code around the call; and a fast fp32 division computed as `x * rcp(y)` with the measured reciprocal table, in the evaluator, the taint monitor, and (on verified `allows_measured_tags=True, fp32_ftz=True` profiles) the witness replay. In addition, `lean/AIRLean/Sem/SpecUlp.lean` encloses float and half transcendentals in sound ULP intervals so ordered comparisons and integer conversions (`fptosi`/`fptoui`) whose interval lies strictly on one side of the threshold (or converts to one unique integer) remain DEFINITE while straddling comparisons or conversions stay SUSPECT. Packed FP8/FP4 and MX scale ops (`lean/AIRLean/Sem/PackedFloat.lean`) and verified bit-exact tensor-op types (`lean/AIRLean/Sem/Tensor.lean`; note `exactTypesNax` on Apple10/Apple11 NAX where half/bfloat→f32 and half→half accumulation stay approximate) are exact; unmeasured tensor layouts stay SUSPECT (`simdgroup_barrier` divergence and intra-threadgroup texture races are DEFINITE when inputs are exact and witness-replayed). Ray-tracing intersection outputs (`lean/AIRLean/Sem/Raytracing.lean`) and rasterizer-interpolated / `[[stage_in]]` render built-ins (`lean/AIRLean/Sem/Render.lean`, while deterministic IDs like `vertex_id`/`instance_id` stay exact) also carry `Lvl.apx` taint (`Val.poison` in witness replay). Witness replay (`airlean-check`) accepts `--rcp` on verified `allows_measured_tags=True, fp32_ftz=True` profiles (marking computed-divisor index-path fast fp32 divisions exact and tagging `details.math_tables = True`), staying unknown/SUSPECT otherwise. |
| An fp32 product, quotient or fma below 2^-126 is a zero of its sign | Measured on M4 Pro ([apple-gpu.md](apple-gpu.md) 4.3): with fp32 denormals off, the GPU flushes a product, quotient or fma on its exact value, before rounding. The evaluator does the same (`Float.tinyFix`), so no value-based claim rests on a `2^-126` the GPU does not produce. |
| Same-SIMD-group conflicts are SUSPECT, and say whether they are convergent | Convergent store-then-load inside one SIMD group was never stale on M4 Pro; accesses in different arms of a divergent branch run in a back-end-chosen order that can differ from the evaluator's. A collective orders two lanes' accesses only if both took part in it. |
| Two-word int64 atomic adds are SUSPECT `atomic64-emulation` | PyTorch `c10::metal::AtomicType<long>::atomic_add` adds the low and the high word separately: the final sum is right, but the 64-bit update is not atomic. Reported when two threads do it on the same 8-byte slot. |
| Values returned by contended atomics are schedule-dependent | Which old value a `fetch_add` / `exchange` / `compare_exchange` returns is the schedule's choice, even for the first thread to arrive, so such results are tainted: an address, branch or divisor that depends on them gives SUSPECT. An atomic load is tainted when another thread wrote the location atomically and no threadgroup barrier orders the write before the load. A spin-wait (`while (load(flag) != 1)`) clears the taint at the loop exit, so a plain read after it can still be a DEFINITE race; `if (load(flag) == 1) read` is SUSPECT. Known gap: a load that comes, in the evaluator's order, before a write another schedule could put first. Lean: `lean/AIRLean/Model/Atomics.lean`. |
| Returning before a barrier that others execute is SUSPECT `barrier-divergence` | Undefined per the Metal specification (`lean/AIRLean/Model/Barriers.lean`, `barrier_deadlock`), but it completes on Apple GPUs (exited threads do not block). Never DEFINITE; the message says "UB per the Metal spec; completes on Apple GPUs". |
| A read past the bound *tensor* that stays inside its MTLBuffer is `oob-tensor`, decided by where the value goes | PyTorch's MPS allocator rounds every storage's MTLBuffer up (and reuses larger buffers), so `embedding_bag` with index == num_weights read the row after the weight without leaving the MTLBuffer: neither shader validation nor the whole-buffer model sees it. The recorder records each read-only aten input's storage (`BufferBinding.extent`; arguments the op may write are skipped, a resize moves them). Bytes outside that storage read as "stale" garbage, reported when the value reaches an address, a divisor, a branch that controls device stores, or a device store into a tensor's storage. DEFINITE only with an exact extent and no taint. Only the storage is the extent, never the view. MLX and Inductor kernels get no extents, so their padding reads are never reported. |
| A read past a byte range the program declared is `oob-annotated`, never CONFIRMED | The same rule as `oob-tensor`, with the extent from `airlean.client.extent(buffer, offset, nbytes)` (`extent_src: "annotation"`; [usage.md](usage.md)) for programs whose tensors share one MTLBuffer (ggml). The extent is the program's word, so a wrong annotation would make a wrong finding: it is its own kind, its message says "per the program's annotation", no rule makes it CONFIRMED, and it is in preview. A tensor extent wins over an annotation on the same binding. |
| `freeze` keeps inactive-lane and stale garbage | `freeze` stops LLVM poison, but garbage the hardware returned stays garbage. Inductor's emulated 64-bit `simd_prod` / `simd_max` freeze the accumulator in each shuffle iteration, which hid inactive-lane reads that reach the output (pytorch/pytorch#207536). Poison, undef and uninitialised values still become plain taint at a `freeze`. |
| An exclusive SIMD prefix excludes the lane's own input | ggml `kernel_cumsum_blk_f32` gave a false DEFINITE uninit-read: the shadow of `simd_prefix_exclusive_*` / `quad_prefix_exclusive_*` included the lane's own input. It covers the lanes below only. |
| Garbage times a clean exact zero is SUSPECT | MLX `affine_qvm_*` on a vector shorter than 32: lanes past its end multiply unloaded weights by scale 0 and x 0. The product is 0 for any finite garbage, so an `fmul` or `fma`/`fmuladd` product of garbage and a clean ±0 is tainted, not garbage: its use is reported as SUSPECT, with the note that it changes the result only if it is inf or NaN. |
| A constant filling operand read from an inactive lane is SUSPECT | torch `count_nonzero_prefix_sum_*` and `scatter_nonzero_indices_*` (`torch.nonzero`) scan with `simd_shuffle_and_fill_up(v, 0, d)` over a partial SIMD group; the lanes below `d` take the filling operand, the same constant in every lane, and the results were correct on M4 Pro. The lane gets the constant (what M4 Pro returns), tainted. Data operands read from inactive lanes stay DEFINITE. |
| GPU pointers stored in memory are resolved, or the access is SUSPECT `unresolved-pointer` | PyTorch `ampNonFiniteCheckAndUnscale_*`, `index_put_*` and `index_select_*` read through device addresses the host wrote into a buffer or a `setBytes` blob. The recorder lists each stored pointer (`Dispatch.pointer_fixups`) and the buffers it points into (`Dispatch.resources`). It lists every aligned 8-byte value inside a buffer's GPU address range, so in numeric data a fixup can be a coincidence (two `uint32` indices can form one). The element type of the holder decides (`lean/AIRLean/Rec/Case.lean`, `pointerHolder`): floats, halves, bools, integers narrower than 8 bytes and structs or arrays of only such numbers are never rewritten; byte buffers (`char*`, as ggml binds every tensor) get a tainted pointer; 8-byte integers keep the raw GPU address; pointers and other structs get the pointer. A raw GPU address that lies in a recorded buffer of the launch is moved into that buffer; any other access through one is SUSPECT `unresolved-pointer`, never an out-of-bounds finding. |
| A buffer bound with `setBuffer:nil` is a null pointer; one never bound is SUSPECT | PyTorch `fused_adam_*` bind an absent `grad_scale` / `found_inf` with `setBuffer:nil` and test `if (found_inf && *found_inf == 1)`. The recorder lists such indices (`nil_buffers`, [architecture.md](architecture.md)); the kernel gets a null pointer there (the null test fails on the GPU too). An index never bound stays SUSPECT: Metal does not say what it holds. A null access is DEFINITE only when its address cannot come from such an unbound argument, and the witness replay never confirms a claimed fault in an unbound buffer. |
| An in-bounds access through a pointer that left its object is SUSPECT `gep-roundtrip` | PyTorch `sort_block_*` and MLX `block_sort` compute `tv + st + hsz + diag - p`, whose intermediate pointer can lie past the threadgroup array before `- p` brings it back. An `inbounds` GEP outside its object is poison in LLVM IR, so the access is UB at the IR level although it lands inside the object. Reported as `oob-read` / `oob-write` with `details.rule` `gep-roundtrip` and the advice to add the offset once (`p + (a - b)`). Never DEFINITE: a miscompile would show as wrong output. |
| A misaligned access whose elements are naturally aligned is SUSPECT | An MPSGraph kernel loads pairs of floats as one 8-byte-aligned vector from a tile with an odd row length; Apple GPUs access each element at its own address ([apple-gpu.md](apple-gpu.md) 3.4), so the load reads the intended bytes. An access below element alignment, such as a float at an odd byte offset, stays DEFINITE. |
| An element-aligned misaligned load is CONFIRMED only when the GPU result is a merged load's | Apple's back end merges consecutive such loads, and the merged load reads from the address rounded down to 4 bytes ([apple-gpu.md](apple-gpu.md) 3.4). Stage D makes the finding CONFIRMED (`details.observed`), with a CONFIRMED `gpu-interp-mismatch`, only when the per-element result differs from a GPU result that is the same in 3 runs, and a re-run that reads such loads from the address rounded down to 4, 8 or the vector alignment matches the GPU on every compared element. Every threadgroup must have run, with no other cap. |
| A float compare-exchange loop decided by a float compare is DEFINITE `float-cas-compare` | Static AIR lint (`lean/AIRLean/Verdict/Lint.lean`, decided by `verdictcheck` `lint`): an `air.atomic.*cmpxchg*.f32` whose returned value feeds an equality `fcmp` (`oeq`, `ueq`, `one`, `une`) that decides a branch. The hardware exchange compares bits, the loop compares floats (+0 == -0, NaN), so a failed exchange can end the loop and lose that thread's update. Whether the loop exits is a fact of the shipped code, so it is DEFINITE. The lint runs on the binary that ships, because the current offline compiler emits a bitwise `icmp` for the same source. |
| A barrier in thread-dependent control flow is only a SUSPECT `lint-lead` | `verdictcheck` `barrier-leads` (`lean/AIRLean/Verdict/BarrierLint.lean`) flags a branch on a thread or lane position whose sides reach different threadgroup barriers first; returning paths are ignored. It is a lead, not a finding of a launch: the verdict is stage B's `barrier-divergence` on a recorded launch. |
| Short `setBytes` blobs are checked by stage B's byte bounds, not a static `air.arg_type_size` lint | Stage B (`leaneval` + `monitorcheck` + `airlean-check`) models each `setBytes` binding with its exact recorded byte length (`BytesBinding.data`), so any load past the blob's end is already reported as `DEFINITE` `oob-read` (e.g. reading field `c` at offset 8 of an 8-byte blob for a 16-byte struct). A separate static `setBytes < air.arg_type_size` lint is therefore omitted: kernels that legitimately pass a shorter prefix struct and never load trailing fields remain clean. |
| `DEFINITE` OOB findings carry `primitive` and `input_controllable` labels | Native Stage B checks (`lean/Cmd/NativeChecks.lean`) classify each `DEFINITE` OOB finding's primitive (`device-oob-read`, `device-oob-write`, `threadgroup-oob-read`, `threadgroup-oob-write`, `setbytes-oob-read`, `tensor-oob-read`, `annotated-oob-read`) and replay the witness threadgroup in Lean (`leaneval`) with single-byte input perturbations. `details["input_controllable"]` is `True` only when flipping one input byte moves the fault address of the same `(kind, line)` to a different address, and is surfaced in SARIF `properties` (`primitive`, `input-controllable`). It never changes `tier`. |

Messages that carry measured facts (no tier change): uninitialised threadgroup and thread reads
say that M4 Pro reads 0 (a repro there is usually silent); threadgroup out-of-bounds accesses that
stay inside the threadgroup's total allocation say that the validation layer cannot see them
(never CONFIRMED by replay; a write corrupts the neighbouring variable); grid-overflow launches
state how many threadgroups the GPU actually executes, `ceil((N mod 2^32) / T)`.

### Inter-dispatch findings

| Kind | CONFIRMED | DEFINITE | SUSPECT |
|---|---|---|---|
| `dispatch-race` | DEFINITE, and a GPU replay of the pair in one concurrent encoder without a barrier differs from the (stable) result with a barrier | Two operations are unordered (rules below); the access sets are complete or the conflicting bytes are untainted; a write of one overlaps a read or write of the other; the written value (from an access set that ran every threadgroup) differs from what the other side sees otherwise; and that kind of unordered pair, in that direction (RAW, WAR or WAW), was observed to overlap on M4 Pro (`OBSERVED_UNORDERED`, [apple-gpu.md](apple-gpu.md) 6) | Buffer-level overlap only (kernel not analysed, tainted addresses, threadgroups not run within the time limit, a grid over 65,536 threadgroups), same-value writes, partial barriers, two Metal 3 encoders of one command buffer, command buffers serialised by timing, a command buffer whose queue is unknown, a blit ahead of the dispatch in one queue, two blits, an ordinary dispatch followed by an indirect command buffer command in a concurrent encoder |
| `launch-limit` | A sentinel replay of the recorded launch changes no byte of any bound buffer (skipped), while a control launch of the same kernel within the limit on the same bytes changes some | Threads per threadgroup above the pipeline's `maxTotalThreadsPerThreadgroup` or 1024 (measured: skipped silently); threadgroup memory above the hardware profile's verified working ceiling (`tg_limit`: 48 KiB on M1/M2, 64 KiB on M4 Pro / M5 Pro / M6; measured: corrupt) | Threadgroup memory between 32 KiB and that ceiling (works on tested hardware; a portability violation) |
| `gpu-error` | The command buffer completed with status Error and later work bound its buffers | - | Status Error, nothing used its buffers afterwards |
| `host-race` (preview) | - | A guard-mode trap shows the CPU reading a byte that a dispatch of a committed, not yet completed command buffer writes exactly, with a value (from an access set that ran every threadgroup) that differs from the byte before; the command buffer waits for and signals no event and none ahead of it in its queue waits for one; its kernel uses no atomics, fences, coherent or volatile accesses; and no system call failed under the guard | A CPU write (its value is not recorded), a blit, an unknown or tainted access set, an unknown status, an event the CPU may synchronise with |
| `unwritten-read` (preview) | - | A launch of an `mx.fast.metal_kernel` kernel leaves bytes of an output unwritten (an access set that ran every threadgroup, no write at an unknown address), nothing earlier in its command buffer may write that output, and a later dispatch that binds the buffer before any other writer uses those bytes, run with them uninitialised, as a stored value, an address, a divisor or a branch that controls device writes; both snapshots hold the bytes alike, the reader's holds the values the kernel wrote, the use is untainted and the reader writes none of those bytes | The snapshots miss some of the bytes or do not show the kernel's values, a tainted use, generated inputs in the reader's run, the reader writes some of the bytes |

`host-race` reads the trap events of the recorder's guard mode (`MTLREC_GUARD=1`,
[architecture.md](architecture.md), "Guard mode events"), which installs `mprotect`
`PROT_NONE` page guards and a `SIGBUS`/`SIGSEGV` handler in `interpose.m` to log CPU accesses
to in-flight GPU buffers. A trap is not a race when the command buffer, or one committed after
it to the same queue, completed or was waited for before it, when the program saw a shared event
that the command buffer signals after the operation, or when the trapped byte is outside a
complete, exact access set (a neighbour on the same page).

`unwritten-read` (`lean/Cmd/HazardExtCmd.lean`, `lean/AIRLean/Hazard/HazardRules.lean`): MLX allocates a custom kernel's outputs
uninitialised from its buffer cache unless the call gives `init_value`, so bytes the kernel
does not write hold an earlier array's data. When the two snapshots of an unwritten byte differ,
something the trace does not show wrote it: no finding. A blit copy of the output is followed
one step. A reader that only copies the garbage into elements the program later discards still
gives a DEFINITE: the check does not follow values a dispatch stores. At most 64 producer
launches of a process are run, and at most 2 readers of one (producer kernel, output, reader
kernel) shape; the work these caps skip is a coverage note. Only `custom_kernel_` launches with
source are producers: for other kernels the recording does not say whether an output's old
contents are garbage or an input donated to it.

A `gpu-error` names the error class of its `MTLCommandBufferErrorDomain` code (page fault,
invalid resource, timeout, out of memory, not permitted, internal, ...; `error_class` in JSON).

Ordering rules (each errs towards "ordered", so a sync object the recorder misses can only hide
a race). `lake exe airlean-bin hazardcheck` decides every pair with the Lean model of
`lean/AIRLean/Hazard/CmdOrder.lean` ([lean.md](lean.md)):

| Rule | Why |
|---|---|
| Serial compute encoders and blit encoders order their commands; a concurrent encoder orders two dispatches only through a memory barrier between them whose scope includes buffers, or whose resource list contains the buffer | Metal specification; measured on M4 Pro (`hazards.ordering`): a concurrent encoder without a barrier read stale data. |
| Commands of one `executeCommandsInBuffer` call in a serial encoder without a `setBarrier` between them are unordered (`icb-call`); separate calls are ordered. Recordings before format 2.2 do not say which call ran a command: there every such pair is ordered | Measured on M4 Pro (`hazards.ordering_icb`, [apple-gpu.md](apple-gpu.md) 6). |
| A barrier that covers only textures or other resources gives SUSPECT (`concurrent-encoder-partial-barrier`), never DEFINITE | On M4 Pro every such barrier still ordered the pair. |
| Across encoders and command buffers of one queue only *untracked* buffers can race: Metal orders tracked buffers there, and two passes that bind the same tracked buffer, one of them at an argument not declared read-only, are ordered as a whole, in queue order. Across queues tracked pairs are candidates too, SUSPECT only (`cross-queue-tracked`) | Tracked pairs across command buffers of one queue were never stale on M4 Pro; across queues they were (`hazards.ordering`, `hazards.tracked_pass_edge`, `hazards.ordering_blits`). MLX allocates every buffer untracked; heaps default to untracked. |
| Fences (`updateFence`, then a `waitForFence` after it in call order or in the queue), events (`encodeSignalEvent` or `setSignaledValue:` with a value at least the waited one) and host synchronisation (`waitUntilCompleted`, a final `status` read, a shared event seen on the CPU) before a later commit or `setSignaledValue:` order a pair; chains of them in any mix are followed, in either direction (the later-encoded operation may run first) | MLX orders its encoders with fences and its streams with events (verified in `lean/AIRLean/Hazard/CmdOrder.lean` and `airlean-test native-suite`). |
| Two Metal 3 encoders of one command buffer without a fence give SUSPECT (`cross-encoder`) | Unordered by the specification, but never observed to overlap on the measured Apple M4 Pro / macOS 27.2 (build 26B123). |
| Two Metal 4 compute encoders of one command buffer without a barrier or fence (`cross-encoder-mtl4`) can reach DEFINITE under `hazard` (and CONFIRMED with pair replay); mixed Metal 3/4 pairs, blits/ICBs, and `vis = 0` barriers stay SUSPECT | Observed to overlap (50/50) on Apple M4 Pro / macOS 27.2 (build 26B123) (`overlapRelations` in `Guards.lean` and `HazardRules.lean`). |
| A command buffer that had completed before the other was committed, without the program looking, gives SUSPECT (`*-serialized`) | The program may have synchronised in a way the recorder does not see (a semaphore in a completion handler; MLX's `CommandEncoder::end_encoding` does this). |
| Read/read pairs are dropped using the AIR before any run: read-only arguments, constant address space, unused arguments, stale bindings the kernel does not declare, arguments disabled by a function constant | MLX leaves earlier bindings on the encoder (Metal keeps encoder state). |
| Operations of a command buffer that was never committed are skipped | A recording cut short has uncommitted command buffers whose fence waits were never encoded (MLX encodes them at `endEncoding`). |
| An access set larger than 256 MiB (`ACCESS_MAX_BYTES`) is unknown: the pair can only be SUSPECT | Keeps the analysis of very large recordings within a few GB of memory. |
| Access-set runs cover every threadgroup: the usual sample first, then all others, until the time limit; grids above 65,536 threadgroups (`ACCESS_MAX_THREADGROUPS`) stay sampled. Only complete, untainted access sets drop a pair as disjoint; otherwise the SUSPECT says how many threadgroups ran or that addresses depend on bytes the recording does not hold | ggml binds every tensor of a graph in one MTLBuffer at its offset, so sampled runs left most of its pairs SUSPECT. |
| A GPU address the recorder's pointer scan found in a dispatch's bound bytes, and a buffer made resident with `useResource`, are reachable only when the kernel's AIR can form a pointer from data: a load of a pointer-typed value, `inttoptr`, an atomic returning a pointer, or a call outside the module that is not an AIR or LLVM intrinsic (`Verdict/AirInfo.lean`) | LLVM IR derives every other pointer from arguments, globals and allocas. MLX kernels whose bound data (bool masks) happened to equal a GPU address inside another MTLBuffer gave SUSPECT pairs. |

### Metal API findings (preview)

From the recorder's events; the producers are in preview, so SUSPECT without `--preview`.
Decided by `lake exe airlean-bin apicheck` (`lean/Cmd/ApiCheck.lean`), proved in
`lean/AIRLean/Api/ApiRules.lean` ([lean.md](lean.md#what-lean-decides)). No rule makes these
findings CONFIRMED.

| Kind | DEFINITE | SUSPECT |
|---|---|---|
| `use-after-free` | A buffer was freed (its dealloc, seen by the recorder) while a command buffer with unretained references that uses it was committed and not completed; a command of it reads or writes the buffer (a blit from or to it, or a dispatch that binds it at an argument its kernel's AIR declares and uses); and either it was committed after the free, or the program can have learnt of no finished work in it: no command buffer that is it or may be queued behind it was seen done at or before the free (a host wait, a completion, a status read), and none committed before the free signals an event or runs a kernel that may hand data to the CPU through memory (an MLX fence update, atomics, coherent or volatile accesses) | The buffer was made purgeable while a command buffer used it (whether Metal defers purging is not measured); the program may have learnt of the finished work in one of those ways; no command is known to access the buffer (only bound as encoder state at an index the kernel does not declare or use, `useResource`, no AIR) |
| `api-concurrent-use` | Two threads were inside hooked methods of one compute or blit encoder at once | - |
| `non-resident` | A kernel accessed, through an exact GPU address, a buffer that was not made resident for its launch (not bound on its encoder, not given to `useResource`, its heap not to `useHeap`, never added to a residency set); the process was recorded with the API census (`MTLREC_CENSUS=1`), which is complete and names no unhooked residency call; and the encoder made nothing resident after the launch | The address depends on unknown data, or the residency information is incomplete (`details.residency_incomplete`) |

Stage B reports `non-resident` (SUSPECT, `details.exact_address`) where it would follow the
pointer: such an access reads unknown data, as on the GPU, and a store is dropped.
`apicheck` / `NativeChecks.lean` promotes it to DEFINITE (source `api-residency`, preview), and
`airlean-check` witness-replays the address (`lean/Cmd/AirCheck.lean`).
The recorder errs towards resident: an allocation ever added to any residency set counts.

With `record(..., api_validation=True)` (or `MTL_DEBUG_LAYER=1` in the environment) the program
runs under Metal's API validation layer, errors logged instead of aborting. Curated API-validation
messages (`lean/AIRLean/Api/ApiRules.lean`, `apicheck`) become findings of their kind, source
`api-validation`, DEFINITE: today the layer's "destroyed while still required to be alive by the
command buffer" (`use-after-free`) and "missing Buffer binding at index" (`gpu-validation`). Style
warnings (unused bindings, empty encoders) are not findings.
Only what the program's stderr still holds is read (its last 64 KiB).

The recorder keeps only weak references to the buffers bound to an encoder, so it does not keep
a freed buffer alive. It still holds a buffer until commit when its CPU snapshot is checked
then, and until completion with `MTLREC_AFTER=1`; a free in that window shows at the time the
recorder lets go, or not at all.

### Non-termination (preview)

A thread that exceeds stage B's step budget is SUSPECT `nonterminating`, unless the evaluator
proves that it never terminates: then `infinite-loop` (rule `infinite-loop`). The thread runs
on, block by block, until the same block is entered with the same register values (Brent's
cycle detection, floats compared by their bits, at most 65,536 block entries), and between the
two entries:

* every computed value, phi move and branch condition is exact;
* no atomic, fence, barrier, SIMD-group operation, call of a defined function or allocation
  runs (pure math intrinsics only);
* every load reads constant memory, a buffer or threadgroup variable that no write of the
  kernel may reach (the targets of all its writes are known; a texture write reaches the
  buffer backing the texture), or the thread's private memory that no store of the cycle
  writes.

Stores are allowed: they never feed a load of the loop. A launch with an out-of-bounds write,
before or during the cycle detection, is not proven. A spin on memory other threads or the host
write stays SUSPECT (`occupancy-hang` above). A loop without side effects that never terminates
is also undefined behaviour (LangRef `mustprogress`): the back end may drop it, so the GPU may
not hang, but the kernel is wrong either way. `airlean-check` witness-replays `infinite-loop`
(`lean/Cmd/AirCheck.lean`), and the kind stays gated in preview without `--preview`. Stage B's
implementation is in `lean/AIRLean/Sem/Finder.lean`.

### Precision (`analyze --precision`)

An opt-in mode: launches with exact inputs (one per kernel and code, at most 50) run again in
the Lean evaluator (`leaneval --precision`) with a shadow of every float value of `fadd`,
`fsub`, `fmul`, `fdiv`, `fneg`, `fpext`, `fptrunc`, `select`, phi and the calls `fma`,
`fmuladd`, `sqrt`, `fabs`, `exp`, `exp2`, `log`, `log2`; every other value (loads included) is
its own shadow. The shadow is an exact rational; values computed through `sqrt`, `exp` or
`log`, or longer than 4,096 bits, are binary64 estimates, and the report says which.

An operation is reported as SUSPECT `precision-loss` when its result loses at least k
significand bits against its shadow (k = 12 for float, 5 for half, 4 for bfloat) on at least a
quarter of its executions, and on one of them its operands lost fewer than k: the operation
where the loss starts. The cause is `cancellation`, `underflow`, `amplification` (exp, log,
sqrt) or `accumulation` (a running sum in half or bfloat that absorbs its addends). Never above
SUSPECT: losing precision on some inputs is not a bug without a contract; a reference oracle
(the fuzzer, 3/3 runs) decides that. The mode is a run of its own and does not change the
default run of `analyze`. A launch the evaluator cannot take (a sparse buffer, a fast division
without the GPU's reciprocal table) is not run, and the log says so; a run stops at a fault,
keeping what it saw until then. Which operations are reported, their bits and cause are decided
by `lake exe airlean-bin nancheck` (`lean/AIRLean/Nan/Birth.lean`, [lean.md](lean.md)) from each
operation's counts and worst crossing, which Lean recomputes; without a current `nancheck` or
`leaneval` the run stops (exit 4).

### Neighbour-fill confirmation

GPU validation does not see every out-of-bounds access (some reads past the end of a buffer
are not reported). With the GPU on, each DEFINITE `oob-read` / `oob-write` of stage B past the
end of a device buffer, in a launch whose inputs are all exact, is replayed via `lean/ffi/metal_host.m`
with the buffer extended past its end (at most 16 MiB): the claimed bytes hold a sentinel, every
other new byte 0, and the launch runs four times without validation, with sentinels A, B, A, B. A
read is observed when the outputs differ between A and B and the two runs of each sentinel agree;
a write when the claimed bytes no longer hold the sentinel. Observed: CONFIRMED (`observed` =
`neighbour-fill`, `fill`), in preview; without `--preview` the finding stays DEFINITE and its
message says what the GPU showed. As in the validation triage, the evidence is the address, not
the thread: some thread of the launch accessed exactly those bytes. At most 8 findings per run are
checked (stats `fill:observed`, `fill:not-observed`).

### SUSPECT auto-triage (`--triage`)

`airlean analyze|check|stream --triage` re-examines SUSPECT stage B findings. Promotion needs the
evidence the target tier needs; dismissed findings leave the report (`Analysis.dismissed`, reason
in `details["triage"]`).

1. **Benign races** (same-value writes, every writer's last value identical, the read of a
   test-and-set `if (flag[i] == C) store(flag[i], K)` against that store): dismissed by default
   (without needing `--triage`). Not benign, and kept as SUSPECT: identical values in a run where
   an atomic returned a value from shared memory (another schedule may give other values), and a
   last-value overlap on a word with more writers than `max_records_per_word` (an unrecorded writer
   may differ). The conditions are proved in a model (`lean/AIRLean/Model/BenignRaces.lean`,
   [lean.md](lean.md)). Benign same-value writes are recognised before the same-SIMD-group rule, so
   lock-step lanes writing the same value are dismissed as well.
2. **Out-of-bounds on a device buffer of a dispatch with exact inputs:** the GPU validation
   replay of that dispatch decides. The same operation at the same offset of the same binding,
   reported in the device or constant address space: CONFIRMED, unless that offset is also past
   another buffer of the launch (a validation report does not name the buffer). A clean replay
   of every thread dismisses a write, but only when the claimed access lies outside the whole
   MTLBuffer (what validation checks); a read stays SUSPECT with a note in
   `details["triage"]`, because validation misses some reads past a buffer.
3. **Taint from unknown inputs** is handled before stage B: of the launches that share a launch
   signature, stage B analyses one whose inputs are all exact (snapshots or stage A's chained
   replay), so a finding that the real data makes DEFINITE already is.

Dispatches with unresolved "(unsupported)" origin words (such as unmodelled linked functions or
incomplete visible function tables, or `function-table(table-changed)` when a table was mutated
after encoding) are not replayed on the GPU and are left alone; Stage A still replays supported
`textures-bound(unsupported)`, replayable `raytracing(unsupported)`, complete
`function-table(unsupported)`, and render-pipeline launches via `lean/ffi/metal_host.m`.

### Apple code

A dispatch runs Apple code when its library lies under `/System/`, when an image under
`/System/` created its library or pipeline (`caller_image`), or when its pipeline links or its
stitched library uses functions from there (`linked_libraries`). Without `--apple-air` it is
not disassembled and not analysed beyond stage A (the GPU validation replay and the sentinel
guards below) and `--live-validation`. With it, AIRLean prints a one-line notice: the
disassembly happens on your machine, the macOS licence restricts it, and the result stays in
the local cache. Every CONFIRMED or DEFINITE finding about Apple code becomes SUSPECT with
`details.apple_code` and `details.apple_tier` set (enforced in `lean/AIRLean/Verdict/Guards.lean`
and `lean/AIRLean/Native/Pipeline.lean`). Without source there is no root cause, the model of
Apple's AIR is not checked against Apple's compiler, and a replay or a validated run cannot tell a
fault from an internal contract of Apple's code (padding it allocates, buffers it sub-allocates).

#### Sentinel guards

Validation may not instrument every Apple pipeline (binary archives) and does not see every
access, so stage A also replays each launch of Apple code whose inputs are all exact four times
without validation, every bound MTLBuffer followed by 16 KiB of sentinel A, B, A, B
(via `lean/ffi/metal_host.m`, using the neighbour fill's method). A write past a buffer is observed when
its guard no longer holds the sentinel (`oob-write`, with the binding and offset); a read when
the bound bytes differ between A and B while the two runs of each sentinel agree (`oob-read`; a
nondeterministic launch gives none). Source `sentinel-guard`, always SUSPECT (it has no tier
rule, so the tier guard refuses anything higher). A guard finding of the kind validation already
reported for the launch is dropped. Launches whose buffers hold GPU pointers (their targets get
no guard) or that bind more than 256 MiB get no guarded replay.

### Linked and stitched functions

For a pipeline built with `MTLLinkedFunctions`, the recorder writes each linked function with
its library's provenance (`linked_functions`: name, source or library path, compile options,
function constants, and for a stitched library its functions and graphs, for a library MPS
built from a DAG its description and functions), its call-site groups (`linked_groups`) and the
libraries involved (`linked_libraries`). The origin says `linked-functions`, or
`linked-functions(unsupported)` when a function cannot be rebuilt (binary functions, a library
of unknown provenance).

- **Stage A** rebuilds the pipeline with the same functions, stitched and DAG libraries
  included, and fails the replay when one cannot be resolved. A launch that binds visible
  function tables the recording describes (format 2.1 `function_tables`, origin
  `function-table`) is replayed with the tables rebuilt; one that binds another stays
  `function-table(unsupported)` and is not analysed. Dynamic libraries
  (`MTLCompileOptions.libraries`, `preloadedLibraries`) are rebuilt from their recorded source
  or file.
- **Stage B** joins the kernel's AIR with the AIR of each function it calls
  (`lean/AIRLean/Native/MetalToolchain.lean`, `xcrun metal-link`), or with the module's own definition when the
  function is linked from the kernel's own library. It also materializes stitched libraries and
  function-constant-specialized linked functions into linkable AIR, and reads Apple's libraries
  only with `--apple-air`; it refuses DAG libraries and a function the module defines that the
  pipeline links from another library. A function the pipeline does not link stays declared: a call
  to it stops the run ("external function ..."), and what was found before stays SUSPECT. A
  function of a recorded dynamic library is linked like a linked function; one defined in two of
  them, or in an unrecorded one, stops the run. A call through a recorded table becomes a switch
  over its entries with a direct call each (`lean/AIRLean/IR/Devirt.lean`): a thread that calls
  an entry not set or past the table triggers `oob-read` (`null-access`, DEFINITE on an untainted
  path and replayed by `airlean-check`). A call through a runtime `[[visible]]` function pointer
  (`airlean.indirect_call`) resolves directly when it matches a defined function and arity (with
  null pointers reporting `oob-read` / `null-access`), and stops with `unsupported` only on an
  unresolvable pointer or arity mismatch. If a visible function table was mutated after encoding
  (`table_changed`), `DEFINITE` findings are demoted to `SUSPECT`.

The repeat-run nondeterminism check skips such pipelines (the linked functions may use
atomics). Findings of both paths carry `details.via` = `linked-pipeline`, a preview path. The
kernel's code identity (`details.code`) includes the linked functions, and such launches are
never served by the result cache.

### Live validation

`check --live-validation` runs the program a second time, after the recorded run, under shader
validation and the API validation layer (errors logged, not fatal), with the recorder writing no
snapshots and the output discarded. Shader validation instruments every pipeline the process
builds, so it also checks the launches stage A cannot replay: MPS, MPSGraph and Core ML
pipelines. Each report names its kernel; the first launch of that kernel in the recorded run is
the finding's witness. Validation zero-fills invalid loads and drops invalid stores, so a report
can be the effect of an earlier one: only the first report of the run, an invalid load or store
in a kernel that is not Apple code and whose name stands for one code in both runs, is
CONFIRMED (source `live-validation`, preview); every other report is SUSPECT. Pipelines built
with binary archives may run code validation did not instrument (`binary_archives` in the
recording): the coverage block names those kernels as "validation coverage unknown". The API
layer's curated messages become `api-validation` findings. The second run's recording is
deleted with the first.

### Known-bug labels

Every finding is matched against a table of known bugs at the level of a kernel family: its
kind, a glob of the kernel name, sometimes a condition on the message or details, and the
affected versions. The table is Lean's (`knownBugs` in `lean/AIRLean/Verdict/Guards.lean`),
augmented with any entries of local bug folders (`known_bugs.json`) ordered by their `order`. A
match adds `details.known_bugs` (id, title, upstream link, the version checked) and a line under
the entry:

```
  known bug: mlx#4740 (FFT reads and writes past the buffer in a partial threadgroup; ml-explore/mlx#4740)
```

A label never hides a finding or changes its tier: the same kernel can have a new bug of the
same kind, and several entries can match one finding.

Some entries are documented library behaviour, not bugs: PyTorch's `index_put_` with
`accumulate=False`, `scatter_` and `index_copy_` write duplicate indices in an unspecified order
(their documentation says so), a true write/write race in `index_put_{8,16,32,64}bit`,
`scatter_set_*` and `index_copy_*`. Such a finding keeps its tier, its line starts with
`documented behaviour:` and says how to change the call, and the advice is to change the call,
not to report the library. The deterministic kernels (`index_put_serial_*`, used under
`torch.use_deterministic_algorithms(True)`) and the accumulating ones get no such label.

Versions. Library entries check the version of the owner label (`library mlx 0.32.5`). Code
whose library the recording does not tell (runtime source, a metallib elsewhere) is matched
without one, and the line says "version not recorded: check it", but only by entries of a
library that ships code that way: runtime source is never MLX's (MLX's is `generated code (MLX
JIT)`), and a metallib file is MLX's only when it is `mlx.metallib` and never PyTorch's (which
passes its metallib as data). Your own kernels and Apple framework code never match a library
entry. An entry gives either the first fixed release of each release line (`fixed`,
OSV-style: later release lines have the fix too) or the newest release seen affected
(`last_affected`). From `last_affected` the fix is taken to be the next patch release for MLX,
which releases from main, and the next minor release for PyTorch, whose patch releases come from
release branches with cherry-picks only. The fuzzer's table uses the same rule. Apple entries
(Apple's compiler, any owner) are keyed by the macOS version the analysis runs on: from the
first version seen affected to the first fixed one.

### Grouping

The text report and the `--report` file show findings of one root cause as one entry
(`lean/Cmd/ReportCmd.lean`); `--json` keeps every finding and gives each the number of its group.
Grouping changes no tier, and findings of different tiers or kinds are never grouped. Two
findings are grouped when they are of one tier and kind and share the first anchor of this list
that applies to them:

| Anchor | Findings | Why one root cause |
|---|---|---|
| Buffer | `dispatch-race` on the same MTLBuffer of one process | one missing ordering around that buffer |
| Other access | `race` in one kernel and code whose other access is on the same line, a different line from its own | one missing barrier before that access |
| Witness threads | the same pair of witness threads in the same launch, in one kernel and code (barrier divergence at every barrier after one early return, same-value writes) | one divergence or one access pattern |
| Family | SUSPECT findings (without a witness thread pair) of the same kind, owner, rule, and kernel family | collapses noisy per-specialisation SUSPECT leads into one family |
| Place | CONFIRMED/DEFINITE findings in one kernel and code at the same source location or AIR line | the same code across launches |

Each entry ends with one line of what to do about its kind (`advice` in
`lean/AIRLean/Verdict/Guards.lean`). For SUSPECT that line first says how to check that the
finding is real: `--triage` for stage B's races and out-of-bounds accesses, this document for the
others.

### Witness certificates (`--witness DIR`, `airlean verify`)

`airlean analyze|check --witness DIR` writes one small JSON file per DEFINITE finding (or
CONFIRMED from DEFINITE) of the four stage-B-replayed producers (`sem`, `tensor-op`, `hazard-sem`,
`api-residency`) that has a witness thread, and per DEFINITE `launch-limit` of the launch check
([lean/AIRLean/Rec/Cert.lean](../lean/AIRLean/Rec/Cert.lean), schema `airlean-witness` version 2). It
holds:

- the recording's path and the launch: process, image, seq, kernel, code identity, grid and
  threadgroup size, the byte offset and sha256 of its dispatch line, the sha256 of its source
  and its library path;
- the path and sha256 of the AIR stage B ran;
- one entry per binding and pointer target: the sha256 and length of the bytes stage B got (and
  of the bytes before its offset), where they came from (`snapshot`, `chained` from stage A's
  replay, `window` or `unknown`) and whether they were exact (`valid`);
- the witness thread(s) and threadgroups, the fills of the bytes the recording does not give,
  and the schedule choices (null until the Lean evaluator fills them);
- the finding: kind, tier, AIR line, the fact checked (`alloc`, `offset`, `bytes`, `size`,
  `rule`, `use`, `use_line`), and `bitcode_sha256` / `finding.trust` (a copy of the finding's
  `details.trust` record; `--witness` writes certificates for those stage-B-replayed and launch
  findings only — `lean/AIRLean/Rec/DeciderCert.lean` and `lean/Cmd/AirCheck.lean` also support
  decider certificates for `fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, and `overflowcheck`).

Version 1 certificates (without the line, the AIR path, the byte counts, the witness
threadgroups and the schedule) are still read.

`airlean verify CERT.json ...` re-checks each certificate without the analysis that wrote it.
It runs `lake exe airlean-bin airlean-check` on each certificate, which reads the launch and the bytes from
the recording with its own Lean reader (`lean/AIRLean/Rec/`, [lean.md](lean.md)) and:

1. reads the launch from the recording again (only that line's snapshots) and compares the
   launch fields;
2. checks that the witness thread lies in the grid, and that an out-of-bounds access lies
   outside its size, which must be a size the recording gives that binding (its length, logical
   length or allocation); a `launch-limit` needs an axis with more than 2^32-1 threads;
3. reads the input bytes from the recording and compares every hash, then the AIR's hash (bytes
   from stage A's chained replay are not in the recording: cannot check);
4. replays the witness threadgroup(s) with the Lean evaluator under each fill of the bytes the
   recording does not give, and requires the same kind, AIR line, thread(s) and fact
   ([lean.md](lean.md#what-lean-decides)).

| Verdict | Exit | Meaning |
|---|---|---|
| verified | 0 | every check passed |
| refuted | 1 | a check of the fact or the re-run failed: a bug in AIRLean (report it with the certificate), or a finding that needs other threadgroups to run first |
| cannot check | 3 | the recording, the launch, the input bytes or the AIR differ (another toolchain or library), or the replay cannot decide the finding (a construct or value it does not model, a limit; [SUSPECT by design](#suspect-by-design)) |

Without a current Lean binary (`airlean setup --lean`) `airlean verify` stops with exit 4.

### Fuzzer CONFIRMED conditions

All of the following must hold:

1. The error is at least 10x the tolerance, or a special value, index or exact value differs.
   The tolerance holds for any summation order and accumulator width
   ([Tolerances](#tolerances-of-the-numeric-oracles)).
2. The case reproduces 3 out of 3 times (`reps == 3`), before and after minimisation.
3. The same library's CPU backend passes with the same dtype. For a `special` mismatch in `float16`
   or `bfloat16`, the CPU backend's `float32` path (`cpu32`) must not show the same `special`
   mismatch (`FuzzGate.cpuOk`). One exception (half-precision arbitration): on an exact design
   (`Case.exact_ref`) in float16 or bfloat16, when a stall design shows that the CPU backend
   accumulates the op in half precision (`triage.cpu_half_accumulates`), the library's float32 CPU
   path on the same values must pass instead.
4. The generated stand-alone repro script also reproduces in a **fresh process**.

If GPU and CPU agree with each other and differ only from the reference, the difference is
treated as a convention and dropped. Undocumented tie-breaking (when `tie_documented` is not set)
and fully-masked-row conventions are never promoted to CONFIRMED. The gate is decided by
`verdictcheck` (`observed` `fuzz`), and `lake exe airlean-bin fuzzcheck` verifies that at least one
same failing element is `confirmed` wrong on the GPU and `within` the proved bound on the CPU
(`lean/AIRLean/Fuzz/Check.lean`, [lean.md](lean.md)).

The boundary engine's row-replication oracle (`--oracle boundary`, kind `boundary-rows`)
has its own conditions: rows of the replicated output are wrong against the float64
reference of the small case (or the GPU raises a library-internal error), the largest smaller
replication count that ran is right, the CPU backend at the same count is right, and a second
fresh process gives the same first wrong row (the same error). A documented size check or an
out-of-memory error at the limit is `rejected-at-limit`, not a finding.

### Tolerances of the numeric oracles

The value-checking oracles (the fuzzer, stage D, the ggml audit) report a wrong value only
beyond a tolerance. Their assumptions:

| Assumption | Where |
|---|---|
| **Input-dtype rounding.** The float64 reference is computed from the inputs as the library received them, already rounded to their dtype; a second reference with flushed subnormal inputs is accepted too (`fp32_ftz: true` on Apple M1–M5 Pro, `fp32_ftz: false` on Apple M6, while the fuzzer oracle tolerance still applies flush slack), and an error up to the smallest normal number is tolerated for those dtypes | `lean/AIRLean/Fuzz/Check.lean`, `lean/AIRLean/Verdict/HwProfiles.lean` |
| **Error bounds hold for any implementation.** Each op's bound B allows any summation order and any accumulator at least as wide as the **input** dtype (unit roundoff `u` of the input dtype), e.g. `(n+2) u sum\|x\|` for a sum, 16 ulp for library math functions. The bounds are proved in Lean (`lean/AIRLean/Fuzz/Bounds.lean`, [lean.md](lean.md)) | `lean/AIRLean/Fuzz/Bounds.lean`, `lean/Cmd/FuzzCheck.lean` |
| **Default precision.** The bounds assume the libraries' default float precision (`MLX_ENABLE_TF32`, `PYTORCH_MPS_FAST_MATH`, and `TORCH_ALLOW_TF32_CUBLAS_OVERRIDE` unset); a run under such settings is not judged by these bounds | `lean/AIRLean/Fuzz/Check.lean` |
| **The margin.** A value mismatch is a candidate only when `\|got - ref\| / B >= 10` (`MARGIN`); special values (NaN, infinity, sign of infinity), indices, integers and unwritten outputs are compared exactly | `lean/AIRLean/Fuzz/Check.lean`, `lean/Cmd/FuzzCheck.lean` |
| **Half precision makes some bounds vacuous.** With the input dtype's `u` (2^-11 for float16, 2^-8 for bfloat16) and a margin of 10, 10x the bound reaches the size of the correct result at these sizes, so an output of 0, or a sum that drops terms, is not a candidate there; only special values, indices and unwritten outputs are still caught. float16 / bfloat16: `sum`, `mean`, `cumsum` from n = 203 / 24 terms (`10 (n+2) u >= 1`); `matmul` from K = 203 / 24; `softmax` from n = 185 / 6 (`10 (n+20) u >= 1`); `rms_norm` from n = 396 / 38; `scaled_dot_product_attention` from at most 189 / 10 keys. float32 sums would need n >= 1,677,720, above the generator's largest reduction. Such bugs are left to the metamorphic relations and to exact designs | `lean/AIRLean/Fuzz/Bounds.lean`, `lean/AIRLean/Fuzz/Check.lean` |
| **Exact references for integer data.** For `sum`, `cumsum`, `matmul` and `addmm`, small-integer data whose partial sums, in any order, fit the input dtype's significand (with `addmm` alpha, beta in {0, ±2^k}) yields an exact, representable float64 reference compared bit for bit (`exact_ref`, kind `exact`). This closes the half-precision gap above for those cases | `lean/AIRLean/Fuzz/Check.lean`, `lean/AIRLean/Verdict/Observed.lean` |
| **Special values at structural positions.** Placing one NaN, ±inf, -0 or subnormal at the first, last, SIMD or tile boundary, or middle position of an op's axis is judged with documented NaN/Inf conventions decided in Lean (`lean/AIRLean/Fuzz/SpecialVal.lean`). Undocumented or library-varying conventions stay `unchecked` | `lean/AIRLean/Fuzz/SpecialVal.lean`, `lean/Cmd/FuzzCheck.lean` |
| **Determinism.** Running a case 3 times on the GPU and comparing outputs bit for bit (NaN payloads aside; ops with documented atomic float accumulation skipped) produces SUSPECT `nondeterminism`, never CONFIRMED: a race needs the recorder (stages A and B) | `lean/AIRLean/Verdict/StageA.lean` |
| **Most ops have only the float64 oracle.** For most fuzz ops no metamorphic relation decides on its own, so their GPU result is judged only against the float64 reference; the CPU backend must pass the same bound before a mismatch is CONFIRMED (`FuzzGate.cpuOk`) | `lean/AIRLean/Verdict/Observed.lean`, `lean/Cmd/FuzzCheck.lean` |
| **Stage D (GPU against the Lean evaluator).** Bytes the AIR determines exactly are compared bit for bit. Bytes that depend on approximate operations get `max(16 x the Monte-Carlo spread over 3 perturbed runs, 8 ulp, 2^-6 relative)`; mismatches there are SUSPECT | `lean/AIRLean/Native/Pipeline.lean`, `lean/Cmd/NativeChecks.lean` |
| **ggml audit.** Uses the NMSE thresholds of llama.cpp's own `test-backend-ops`, per op (for example 5e-4 for matmul, copies and convolutions, 1e-7 by default) | `lean/AIRLean/Verdict/Observed.lean` |

A bound that is too tight would produce a false CONFIRMED; the margin, the 3/3 reproduction and
the CPU cross-check guard against that. A bound that is too loose hides bugs.

### False-positive reports

A CONFIRMED or DEFINITE finding that is not a real bug breaks AIRLean's first rule, so reports
of one (the "False positive" issue template, label `false-positive`) come before other work.
AIRLean is maintained on a best-effort basis; the aim is to acknowledge such a report within 7
days. Once the false positive is reproduced from the printed finding, the library version and
the reporter's script:

1. **Demote it within the release.** If the fix is not ready within 14 days, a patch release
   puts the finding's kind (or its producer, `details["source"]`) back into the preview table,
   so its findings print as SUSPECT. Demotion is per kind or producer, never per kernel or
   library.
2. **Fix the cause** in the evaluator or the tiering rules, never by filtering one kernel name.
3. **Keep it fixed:** a row in [bugs.md](bugs.md) section C (and an entry under
   [Rules that prevent false positives](#rules-that-prevent-false-positives) when adding a general
   rule) plus a regression test in `tests/test_airlean.py` and/or
   `lean/CmdTest/NativeSuite*.lean` (`lake exe airlean-test native-suite`). A demoted kind leaves
   the preview table again by the rule of the [Preview gate](#preview-gate).

Do not attach raw recordings: they contain buffer contents
([SECURITY.md](../.github/SECURITY.md#threat-model)). Instead, run
`airlean report-fp REC.jsonl --fingerprint ID` (or `--seq N`, optionally with `--archive`) to
produce a redacted, minimized repro bundle alongside a path-free environment summary, a
ready-to-use `suppress.toml`, and pre-filled `ISSUE.md`, and review `bundle/buffers/` before
attaching. A report that cannot be reproduced gets the `needs-repro` label.

### Confirming a new finding

1. **User-level repro:** check that the public API shows a symptom (wrong values, a neighbouring
   array overwritten, nondeterminism, a large slowdown) in a fresh process.
   Undefined behaviour that is certain but has no symptom should be noted as "silent".
2. **Latest release:** install the latest release into a separate venv and run the same repro.
3. **Fixed-kernel comparison:** re-run `airlean check` (or replay the recording with the fixed
   kernel / upstream patch applied) and check that the finding disappears. If it does not, it is a
   false positive or a different bug. If the kernel signature changed, say that the comparison
   is not possible.
4. **Upstream search:** search issues and pull requests to see whether it is already known.
5. **Root cause:** match the recorded arguments (e.g. `bias_stride = 0`) against the kernel
   source and write down the root cause.
6. Once the bug is public upstream (`.github/CONTRIBUTING.md`, "Publishing a bug"; until then keep it in
   `AIRLEAN_PRIVATE_BUGS`), add it to [bugs.md](bugs.md); if a sanitizer stage found it, add a
   fixture to `tests/test_airlean.py` and/or `lean/CmdTest/NativeSuite*.lean`.
