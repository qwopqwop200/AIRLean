# Re-detection and false-positive benchmark

> **Note (Lean-native migration):** The Python benchmark/fuzz/target harnesses previously under
> `airlean/dev/`, `airlean/targets/`, `airlean/fuzz/`, `eval/`, and the legacy `scripts/` and
> `tests/{targets,cli,core,sem,symb,fuzz}/` directories were retired when AIRLean migrated to its
> compiled Lean 4 native engine. The tables and methodology below preserve the historical empirical
> benchmark and coverage measurements; active regression, contract, and unit verification runs via
> `cd lean && lake exe airlean-test native-suite` (`37` compiled Lean suites) and the `8` root
> pytest files in [tests/](../tests/README.md) (`tests/test_native_suite.py`,
> `tests/test_contracts.py`, `tests/test_native_cli_e2e.py`, `tests/test_regression_bugs.py`,
> `tests/test_recorder_and_api.py`, `tests/test_metal_host.py`, `tests/test_docs_and_hygiene.py`,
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
by `tests/test_regression_bugs.py` and `tests/test_contracts.py`). Setting up the historical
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

## Baselines and snapshots

### GPU gate and real-recording ledger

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

### Snapshot format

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
change of what a key means would write `"format": 2`. `tests/test_contracts.py` checks the
frozen contract schemas and `tests/test_regression_bugs.py` checks regression fixtures against
committed snapshots.

## Method

### Cases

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

### Fuzzer promotion rules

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

### Controls

Control cases (`C-*`) run the same paths where the bug is absent: the regress negative controls
(`airlean/dev/workloads_*.py`), the fixed kernels or fixed launch of the regression fixtures,
fuzz seeds of fixed bugs on library versions where they are fixed (a pinned torch nightly, a
pinned MLX main commit, MLX main with an upstream fix patch applied), Inductor sanitizer runs on
the nightly, two short fuzz campaigns (torch nightly reduce family, MLX main reduce/softmax), the
boundary rows case on a fixed MLX, and large-stride probes whose index math is 64-bit.
Every CONFIRMED/DEFINITE finding on a control is a false positive. `--list` shows the exact
versions.

### Bug classes

memory safety (out-of-bounds, 32-bit offset overflow, uninitialised / inactive-lane reads,
launch truncation), race (including lost atomic updates), numeric/semantic (wrong values from
a wrong algorithm, stride or dispatch decision), missing kernel/abort (exceptions, aborts,
segfaults), compiler (Apple GPU back end).

## Results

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

### Summary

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

### Limits and threats to validity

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

## Planted defects (random kernels)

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

## Held-out historical bugs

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

### Method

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

### Results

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

## What the tool does not catch, and why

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

## Validation

### Proof hygiene

Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable built from the proofs
([lean.md](lean.md)). CI and the fast suite run these checks:

```bash
python3 scripts/lean_forbidden.py lean                                                     # prints "clean: N Lean files", exit 0
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean  # only propext, Classical.choice, Quot.sound
cd lean && lake build airlean-test && lake exe airlean-test native-suite                   # 37/37 compiled native Lean suites
```

### Lean re-check of the known findings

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

### Active verification suites & historical snapshots

| suite / snapshot | what | command |
|---|---|---|
| compiled Lean native suites | `37` compiled Lean 4 suites (`lean/CmdTest/NativeSuite*.lean`) | `cd lean && lake exe airlean-test native-suite` |
| fast E2E & contract pytest suite | `8` root test files (`tests/test_native_suite.py`, `test_contracts.py`, `test_native_cli_e2e.py`, `test_regression_bugs.py`, `test_recorder_and_api.py`, `test_metal_host.py`, `test_docs_and_hygiene.py`, `conftest.py`) | `.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"` |
| golden (`tests/golden/`) | 13 GPU-free snapshots + 3 report texts (`tests/golden/report/`) | `.venv/bin/python -m pytest tests/test_regression_bugs.py tests/test_contracts.py` |
| historical GPU gate (`tests/golden/gpu/`) | 55 cases (25 bugs, 30 controls) | *(retired `scripts/gpu_gate.sh`; snapshots kept for reference)* |
| historical ledger (`tests/golden/ledger.json`) | 4 inference runs (MLX, PyTorch MPS, llama.cpp) | *(retired `scripts/ledger.py`; snapshot kept for reference)* |
| historical real-workload FP sweep | 14 workloads (12,927 launches; 0 FPs; 1 real `mlx#4772` on MLX 0.32.4; single-machine M4 Pro / macOS 27.2 run) | *(retired `scripts/fp_sweep/run.py`)* |

False-positive policy: any reported CONFIRMED/DEFINITE FP takes priority, is demoted to SUSPECT
within the release, fixed in the Lean evaluator/rules (never by filtering kernel names), and locked
in [BUGS.md](../BUGS.md) section C and the native Lean / regression suites
(`lean/CmdTest/NativeSuite*.lean`, `tests/test_regression_bugs.py`).

## Reproducing the results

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

### Historical interpreter matrix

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

## Kernel coverage

Static Stage B support is checked natively via `lake exe airlean-bin coveragecheck`
(`lean/AIRLean/Coverage/`).

### Headline

Counts from the committed historical scan file
[tests/data/coverage/coverage-exercised.txt.gz](../tests/data/coverage/coverage-exercised.txt.gz).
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

### Committed support ledger

Figures from [tests/data/coverage/stageb-support.json](../tests/data/coverage/stageb-support.json)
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
