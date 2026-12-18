# Differential tests of the Lean evaluator

The Lean evaluator (`leaneval`) must compute what the Python reference interpreter
(`tests/sem_ref/`) computes, launch for launch, or the difference must be explained: a Lean bug,
an interpreter bug, or a documented model choice. `tests/leandiff.py` makes this testable: it
exports launches the interpreter ran as self-contained **cases**, runs any evaluator on them and
prints the first divergence per case.

This test is the only link between the two: nothing here is proved.

```bash
python tests/leandiff.py collect --airsmith 25        # a corpus in out/leandiff/ (not committed)
python tests/leandiff.py compare --exe lean/.lake/build/bin/leaneval tests/data/leandiff
python tests/leandiff.py compare --exe "python tests/leandiff.py eval --no-steps" tests/data/leandiff
python tests/leandiff.py subset out/leandiff tests/data/leandiff   # pick the committed subset
python tests/leandiff.py refresh tests/data/leandiff  # record the interpreter's results again
```

`compare` prints, per case, the first difference, then counts of agreeing, diverging, inexact,
unsupported and failed cases; it exits 1 when a case diverges or fails. `leaneval` takes
`--rcp FILE`, the GPU's reciprocal table (`monitorlean.rcp_file()`), for fast fp32 divisions,
and `--math FILE` for measured transcendental math tables.

## Tests

- `tests/test_leandiff.py::test_lean_evaluator_on_the_committed_cases` (marker `lean`) runs
  `leaneval` on `tests/data/leandiff/` (always skipping `idx_fast_exp-7d2223629c`, which is
  checked separately via `leaneval --finder` for its line-70 DEFINITE `oob-write` under `SpecUlp`
  interval soundness): no case may diverge or fail, and findings must be compared with 0 undecided;
  when the GPU's reciprocal table (`monitorlean.rcp_file()`) is present at least 92 cases must
  agree (0 unsupported), and without it at least 91 must agree (at most 1 unsupported). Run it
  with `pytest -m lean tests/test_leandiff.py`.
- `test_committed_cases_replay_in_the_interpreter` checks that the interpreter still gives each
  committed case's recorded results. A change to the interpreter that changes a value, a finding
  or the trace fails there; when the change is intended, run `refresh` in the same commit. Step
  counts are left out of that test (`eval --no-steps`): they can change with the interpreter's
  accounting while nothing it reports does. They stay in the cases for `leaneval`; when its
  `compare` reports a step divergence, run `refresh` first to see whether the recorded count was
  stale.
- The committed results are the interpreter's without the GPU's math tables
  (`tests/sem_ref/mathtab.py`), so they are the same on every machine. A `refresh` or `collect`
  on a machine with the tables records tabled values; record those cases again with
  `mathtab.tables` returning None.

## Where cases come from

`AIRLEAN_LEANDIFF=DIR` makes every `run_dispatch` call of a pytest run (both
`tests/sem_ref.run_dispatch` and `airlean.leanstageb.run_dispatch`) export its launch into `DIR`
(`tests/conftest.py` wraps both with `leandiff.capture_all`; without the variable nothing
changes). `collect` uses it on:

- **tests**: the pytest files in `leandiff.TEST_FILES` (the `test_sem_*` files, taint, overflow,
  `test_texture_race_simd_barrier.py`, golden and regression tests), with each test's own launch,
  inputs and options;
- **airsmith** (`--airsmith N`): the random MSL programs of `tests/airsmith.py`, seeds `0..N-1`,
  each generator mode (plain, `ext`, `wide`, `more`), as its stage B oracle runs them (needs the
  Metal toolchain, no GPU).

Each export runs the launch twice more (once as given, once replayed from the written case) and
keeps the case only when the two agree on everything but the trace. At the end `collect`
replays every case in a fresh process and drops those that differ (a test that monkeypatched
the interpreter exports runs a clean interpreter does not reproduce). `DIR/log.jsonl` lists every
launch seen, with its case or the reason it was not exported.

A launch is not exported when it needs what such a case cannot hold: pointers stored in memory,
or resources of a kernel that forms pointers from data (`hazard.bindings._forms_pointers`);
bindings with logical lengths or bytes shared with another allocation; textures; more than
`MAX_CASE_BYTES` (256 KiB) of case files; more than `MAX_STEPS` (10^6) interpreted
instructions; or an interpreter stop (unsupported construct). At most `MAX_THREADGROUPS` (64)
threadgroups of the launch's sample are kept. The `aliasing` export (below) lifts the first
three limits.

`tests/data/leandiff/` holds a small committed subset (under 1 MiB across 93 cases; `subset`
picks the smallest case of each kernel, at most 24 KB each and 700 KB in all, in turn from each
test file and airsmith mode, plus hand-added cases).

## Case format (version 1)

A case is a directory:

| File | Contents |
|---|---|
| `case.json` | the manifest (below) |
| `kernel.ll` | the AIR, with line numbers as in the file the interpreter read; what the kernel does not use is blanked (other functions' bodies, unused declarations, attribute groups and metadata, other kernels in `!air.kernel`, comments), and absolute paths are cut to file names |
| `aK.bin` | the bytes of allocation `K` after the interpreter's setup |
| `outK.bin` | the bytes of allocation `K` after the run, for each allocation the run changed |
| `trace.json` | the trace of one thread (below) |

`case.json`:

| Key | Meaning |
|---|---|
| `format` | 1 |
| `source` | where the launch came from: a pytest node id or `airsmith seed N MODE` |
| `air`, `kernel` | the AIR file and the kernel's name |
| `parser` | `parse_module` when the interpreter parsed the whole text (hand-written IR tests); absent: `load_kernel` (the kernel and what it needs) |
| `dispatch`, `grid`, `threadgroup_size` | as in a recording: `dispatch` is `threadgroups` (`grid` counts threadgroups) or `threads` (`grid` counts threads; edge threadgroups are partial) |
| `threadgroups_per_grid` | derived from the three above |
| `threadgroups` | the threadgroups to run, in this order, each `[x, y, z]` |
| `seed`, `max_steps_per_thread` | the interpreter's seed and per-thread step budget (a thread past it is a `nonterminating` or `infinite-loop` finding) |
| `options` | `ftz` (subnormals flushed), and the interpreter options `races`, `strict_memflags`, `report_suspect`, `exit_before_barrier`, `max_records_per_word` |
| `function_constants` | as in a recording: index -> `{"type", "value"}`; `"inf"`, `"-inf"`, `"nan"` for non-finite floats |
| `threadgroup_memory` | `setThreadgroupMemoryLength` per index |
| `allocs` | the memory the bindings point into (below) |
| `bindings` | the kernel's buffer arguments (below) |
| `trace_thread` | `[[tg x, y, z], [thread x, y, z]]`: the thread whose trace is recorded (the witness of the first finding, else thread 0 of the first threadgroup) |
| `expect` | the interpreter's results, in the evaluator's result format with files for memory and trace |
| `max_total_steps`, `findings_only` | optional, set by stage B, never by an export: the launch's step limit, and that an evaluator which cannot decide the findings should answer `unsupported` instead of running for memory alone |

**An allocation:** `id` (`K`), `name` (the interpreter's name, used in findings' `fact.alloc`),
`kind` (`buffer`, `bytes` for setBytes data, `absent` for a function-constant argument not
bound), `space` (address space: 1 device, 2 constant), `size`, `file`, and two lists of byte
ranges `[lo, hi)`: `generated` (bytes the recording did not give; the interpreter filled them,
and every value computed from them is not exact) and `stale` (bytes of the MTLBuffer outside the
bound tensor's storage: a read of them gives a garbage value). Every other byte is exact.
Optional keys:

- `abase`: the offset of the allocation's first byte in its MTLBuffer, against which alignment is
  checked.
- `store`: the MTLBuffer, when another allocation of the case is in the same one (the
  interpreter's address comparisons depend on it, `compile._addr_exact`); without it the
  allocation is alone in its own.

**Aliasing cases.** `export(..., aliasing=True)` (the taint monitor's tests) also writes launches
with views of one MTLBuffer, pointers stored in memory and textures. Allocations of one `store`
then share its bytes: `sbase` is the offset of the allocation's first byte in the MTLBuffer's
bytes, its file holds its part of them, and a write to one is seen in the others where they
overlap. `slots` lists the pointers the setup stored in memory (argument buffers, from the
recording's `pointer_fixups`, which the case keeps): `[holder, offset, target, target offset]`
(with an optional 5th `host` address element for `FinderCase.lean`)
per pointer; an MTLBuffer only a stored pointer reaches is an allocation named `resource <id>`
with no binding. An evaluator stores its own encoding of each pointer there (the holder's file
has the interpreter's). `textures` holds the recording's texture entries (and `texture_args` /
`uninit` map kernel texture arguments and uninitialised byte ranges). In production
`monitorcheck` builds the same case from the launch itself (`lean/AIRLean/Rec/Case.lean`;
`tests/test_lean_case.py` pins it to `_case(aliasing=True)`).

**The finder's case.** `_case(stored=True)` (never written by an export) is the case stage B
runs on; `leaneval` builds it itself from the launch (`lean/AIRLean/Rec/FinderCase.lean`) and
`tests/test_lean_finder_case.py` pins it to the Python form. It has stored pointers (`slots`)
and views in another form, without `sbase`:

- `resource`: a buffer only pointers stored in memory reach (no binding, made after the
  arguments);
- `view: [H, at]`: no file; its bytes are those of allocation `H` from offset `at` on. `H` is the
  MTLBuffer's device view of all of it; when there is none (bindings with logical lengths), `H` is
  an allocation made for the views after all others, with the store's bytes and `holder: [w, r]`
  (whether writes and reads of its views are recorded for race detection), and a race names the
  view the access went through (`lean/AIRLean/Rec/Views.lean`);
- `gpu_addresses`: `[lo, hi, K, start]` per recorded MTLBuffer, its GPU address range and the
  allocation whose byte 0 is at offset `start` of it; `non_resident`: `[lo, hi]` of the buffers
  not made resident;
- `sparse` (a sparse buffer bound whole, without stored pointers or shared bytes): the allocation
  has no file, and its pages are filled on demand as the interpreter does (`Machine._fill_page`,
  `Sem/Sparse.lean`): `page` (bytes), `seed` (`"{seed}:{store}:"`: page `k` uses
  `random.Random(seed + str(k))`), `type_name`, `type_size`, `fill` (the multi-fill pattern or
  `""`), `gen` (generated ranges), `windows` (`offset`, `state` 1 or 2, `file`: the snapshot),
  `ext` (the tensor extent or null) and `limit` (the pages that may be filled). Other sparse
  stores have all their pages filled first.

**A binding:** `index` (`[[buffer(index)]]`), `kind` (`buffer`, `bytes`, `absent`, `nil` for
setBuffer:nil), `alloc`, and for buffers `offset` (the argument points to `alloc + offset` when
`whole`, to `alloc` otherwise), `length` (the bound length), `writable` (the argument is not
read-only), `whole` (the allocation is the whole MTLBuffer, which the kernel may address before
`offset` and up to its end), `extent`/`extent_src` when the recording gave the tensor's storage
extent. A buffer index the kernel declares with no binding is unbound (the interpreter reports
accesses through it).

## The evaluator's protocol

An evaluator is any program that reads case directory paths from standard input, one per line,
and for each writes **one JSON object on one line** to standard output, in the same order,
flushing after each; it exits at the end of its input. Standard error is free. One process
serves the whole batch. Fields:

| Key | Meaning |
|---|---|
| `case` | the path it read (not compared) |
| `status` | `ok`; `unsupported` (a construct the evaluator does not model: the case is skipped, not a failure); `error` (the evaluator failed on the case: a failure) |
| `reason` | for `unsupported` and `error` |
| `threadgroups` | the threadgroups run, in order (a threadgroup with no thread is not run) |
| `steps` | interpreted instructions in all: one per executed instruction other than `phi` (a call counts one, and the instructions of a called function count too), static initialisers included |
| `steps_per_threadgroup` | the same per entry of `threadgroups` |
| `memory` | allocation id (a string) -> the final bytes as lowercase hex, for each allocation whose bytes changed |
| `findings` | list of `{kind, tier, line, thread, other_thread, fact}`: `tier` is `definite` or `suspect`; `thread` and `other_thread` are `[[tg], [thread]]` or null; `fact` holds the keys of `verify.FACT_KEYS` the finding has. Deduplicated as the interpreter does (one per kind and line, the first witness, a DEFINITE one replacing a SUSPECT one) |
| `findings_unsupported` | with `ok` and no `findings`: why the evaluator could not decide the findings (memory and steps are still compared) |
| `trace` | the trace of `trace_thread` (below) |
| `fault` | with `unsupported`: `{kind, line}`, the fault the evaluator stopped at, as a finding kind (`oob-read`, `oob-write`, `div-by-zero`, `uninit-read`, `poison-use`, `nonterminating`). The run after it is not compared, but the interpreter must report it: `oob-*`, `div-by-zero` and `nonterminating` with a finding of that kind at that line, `uninit-read` with that kind anywhere, `poison-use` with `undef-use`, `int-overflow`, `uninit-read`, `inactive-lane-read` or `oob-tensor` anywhere; else the case diverges |
| `inexact` | reasons the run is one of several the semantics allows (`undef`: an undef or frozen poison was given a value; `approx`: an approximate float operation ran; `inactive-lane`, `collective`: a collective read an inactive lane or was not computed; `uninit`: a threadgroup load read a byte never written). A divergence of such a run is counted as `inexact`, not as a failure, except a difference in `findings` |

Every key but `case` and `status` is optional: `compare` compares the keys the evaluator gives
and prints how many cases each field was compared on. For a case it checks, in this order, and
prints the first difference: `status`, `threadgroups`, `trace`, `steps_per_threadgroup`, `steps`,
`findings` (as sets of their `FINDING_KEYS`; other keys are not compared), `memory` (allocation by
allocation, the first differing byte).

**The trace** is a list with one entry per instruction the thread executed (from its first
instruction, at most `TRACE_LIMIT` = 2000; `trace_truncated` is then true), static initialisers
left out: `[line]` for an instruction without a result, `[line, value]` or `[line, value, tag]`
for one with a result, the value as it is once the instruction finished. A value: a scalar as
the unsigned integer of its bits (an `i1` 0 or 1; a float its IEEE bit pattern); a pointer as
`[region, offset]`, the region `aK` (allocation `K`), `@name` (a global, threadgroup globals
included), `threadgroup(N)` (threadgroup argument N), `alloca %x@fn`, or `null` (then the offset
is the raw address); a vector or aggregate as the list of its scalar leaves; `null` when the
value has no memory layout. The tag says the value is not exact: `t` (it depends on generated
bytes), `a` (an approximate operation's result), or a poison kind (`int-overflow`, `gep-oob`,
`undef`, `uninit`, `inactive`, `stale`, `race`); for a vector, one tag per element joined by
commas (`0` for an exact one).

**Schedule.** The witness threads of findings, the race findings and the trace depend on the
order the interpreter runs threads (`Machine.run_tg`): threadgroups one after another in the
given order; in a threadgroup, threads in index order, each until it exits or waits at a
barrier, a SIMD-group collective or a spin-wait; then the waiting collectives fire (SIMD group by
SIMD group) and their lanes run on, and when every live thread waits at a barrier, the barrier
releases them. An evaluator matches these only with the same schedule.

Two evaluators come with the module: `python tests/leandiff.py eval` runs the interpreter on the
case (from the case's files alone), and `python tests/leandiff.py stub` prints the recorded
results (to test the driver).

## The Lean evaluator

`leaneval` (`cd lean && lake build leaneval`, `lean/LeanEval.lean`) parses the case's AIR with
the Lean parser and runs it with `Sem.Eval`, `Sem.GroupEval`, `Sem.EvalDriver` and the concrete
primitives `Sem.Concrete` ([lean.md](lean.md), "Concrete evaluator"), under the stage B finder
`Sem.Finder` ([lean.md](lean.md), "The evaluator as a stage B finder"). It gives `threadgroups`,
`steps`, `steps_per_threadgroup`, `memory`, `findings`, `inexact` and `fault`; not `trace`.

- A run that stops at a fault is `unsupported` with `fault`, since what the interpreter does
  after a finding is not modelled.
- When the finder cannot decide a launch as the interpreter does, `leaneval` gives the
  evaluator's run with the reason in `findings_unsupported` (with `findings_only`: `unsupported`).
- Each finding also has `extra` (what the interpreter's message and details need: the use's line,
  the barrier lines and group sizes, where a poison-like value was read, a count).
- Threadgroups that spin-wait for later ones are parked and resumed as the interpreter does; one
  that nothing releases stops at `nonterminating` on its spin line.
- `--trace` adds `events` (not compared): the shared-memory accesses and barriers in the order
  they ran, each `[tg, thread, kind, region, offset, read, wrote, line]` (`kind`
  `load`/`store`/`atomic`/`barrier`, the region as in the trace's pointers, bytes as hex; thread
  and region `null` for a barrier, one event per threadgroup), at most 100,000
  (`events_truncated`).
