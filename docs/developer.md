# Developer and bug-hunting commands

The commands on this page serve AIRLean's own testing, regression checking and bug hunting. They
live under `airlean dev <command>` (e.g. `airlean dev fuzz`, `airlean dev hunt`, `airlean dev suite`),
require a source checkout (dev packages are not bundled in the PyPI wheel), and are not part of the
stable command line ([compat.md](compat.md#not-part-of-the-contract)). For end-user commands
(`check`, `record`, `analyze`, CI integration and environment variables), see [usage.md](usage.md).

- [Running a library's own test suite](#running-a-librarys-own-test-suite)
- [Known-bug regression and fixed-kernel comparison](#known-bug-regression-and-fixed-kernel-comparison)
- [Hunting on new releases](#hunting-on-new-releases)
- [API fuzzer](#api-fuzzer): [metamorphic oracle](#metamorphic-oracle),
  [large-stride oracle](#large-stride-oracle-32-bit-index-overflow),
  [boundary engine](#boundary-engine)
- [`airlean dev fuzzsan`](#airlean-dev-fuzzsan)
- [`airlean dev fuzz-model`](#airlean-dev-fuzz-model)
- [Exit status of the tool commands](#exit-status-of-the-tool-commands)
- [Tests](#tests)
- [Releasing](#releasing)
- [Differential tests of the Lean evaluator](#differential-tests-of-the-lean-evaluator)

## Running a library's own test suite

A library's own tests produce many realistic launch configurations.

```bash
.venv/bin/airlean dev suite record mlx test_fft test_fast test_reduce
.venv/bin/airlean dev suite analyze out/recordings/suite/mlx/test_fft.jsonl out/recordings/suite/mlx/test_fast.jsonl
```

MLX tests come from `corpus/mlx/python/tests` (fetched by `airlean setup --mlx-air <version>`),
PyTorch tests from `corpus/torch-tests/test_mps.py`; `corpus/` is `$AIRLEAN_CORPUS` if set, and
`<out>/corpus` for an installed package. `--tests-dir` points elsewhere. Narrow PyTorch runs
with `-k "index or scatter"`. `--python` records another interpreter and `--tag 0.32.5` keeps
its recordings apart. A single test file can produce tens of GB of recordings (the default
snapshot cap for suites is 8 MiB). Findings go to
`out/results/suite/<lib>[-<tag>]/<test>.findings.jsonl`.

`suite record` runs pytest with `-c /dev/null --rootdir <tests dir> -p no:cacheprovider` (and `-q`). Pass `-c /dev/null --rootdir <tests dir>` (and `-p no:cacheprovider` to avoid writing cache inside `corpus/`) when you
run a library's test file under `corpus/` yourself:

```bash
.venv/bin/airlean check -- python -m pytest -c /dev/null --rootdir corpus/torch-tests corpus/torch-tests/test_mps.py
```

Without them pytest reads AIRLean's own `pyproject.toml`, whose `--strict-markers` stops
collection at the library's markers.

## Known-bug regression and fixed-kernel comparison

```bash
.venv/bin/airlean dev regress --lib mlx --only layer_norm_short_rows --only fft_partial_threadgroup
.venv/bin/airlean dev regress --lib mlx --reuse --no-gpu --fixed-air head
```

- `airlean/dev/workloads_{mlx,torch}.py`: workloads that hit bugs fixed upstream after the
  installed versions, plus negative controls. The analyser is not told what is wrong.
- `airlean dev regress` records each workload (or reuses the recording with `--reuse`), analyses
  it, and checks the expectation: bug workloads that a sanitizer stage should catch must give a
  CONFIRMED/DEFINITE finding, controls must give none, accuracy bugs (fuzzer territory) are
  informational. `--fixed-air head` re-runs stage B with the fixed kernels' AIR, which must be
  clean; `--no-controls` skips the controls. Results: `out/results/regress/results.json`; exit
  status 1 if an expectation failed, else 4 if a workload could not be recorded.
- The GPU-free core of this is committed as the fixtures of `tests/fixtures/regress/`, checked
  by `tests/core/test_golden.py` and `tests/targets/test_regression_known.py`.

```bash
.venv/bin/airlean dev repro known
.venv/bin/airlean dev repro candidates --mlx .venv/bin/python --torch .venv/bin/python
.venv/bin/airlean dev versions "$AIRLEAN_BUGS_REPO/mlx-scan-exclusive-inplace" --venvs out/venvs/mlx0325 out/venvs/mlxmain
.venv/bin/airlean dev facts ID ... --out FILE.md
```

- `repro known [NAME ...]` checks that each bug of [BUGS.md](../BUGS.md) section B (or the
  named ones; `repro known --help` lists them) shows a real symptom through the public API, in
  a fresh process: REPRODUCED, NOT-OBSERVED or ERROR. `repro candidates` reproduces the
  section A findings under several library versions.
- Every standalone `<folder>/repro.py` (in [`qwopqwop200/AIRLean-bugs`](https://github.com/qwopqwop200/AIRLean-bugs)
  or `$AIRLEAN_BUGS_REPO`) exits 1 when it reproduced its bug, 0 when it ran to the end and saw
  the right result, and 2 when it cannot run (a library, the GPU or a needed version is missing,
  or it failed in a way that says nothing about the bug), through `airlean/dev/repro_contract.py`,
  whose `reproduced()` also prints the observed and expected values. An uncaught exception
  exits 2, never 1. With `AIRLEAN_REPRO_DRY=1` a repro exits 2 before it imports any library.
- `airlean dev versions REPRO` runs one repro (a `repro.py`, its folder, or a BUGS.md id) in each
  venv, one at a time (default: `.venv` and every `out/venvs/*`), and prints the venv, its
  library versions and the result. It exits 4 when a run timed out (`--timeout`, default 1800 s)
  or exited outside the contract, else 0. The latest run per venv is kept in
  `out/results/versions/<triage folder>.json`.
- `airlean dev facts ID ...` writes one facts sheet for a group of BUGS.md rows that go into one
  report: the machine, and for each row its BUGS.md fields, its repro, and the runs that
  `airlean dev versions` saved. It runs nothing on the GPU. The sheet holds facts only, no prose to
  paste: a person writes every report.
- `airlean dev upstream-check snippet.py` records a snippet with the installed MLX and replays the
  dispatch chain on the GPU with the installed and the HEAD kernels (needs both AIR builds;
  `--head-air DIR`, default `out/cache/air/mlx-head/ll`) to see whether a kernel's behaviour
  changed at HEAD. Report: `out/results/upstream/`.

## Hunting on new releases

```bash
.venv/bin/airlean dev hunt fetch mlx latest          # or 0.32.5, a git commit (MLX), 'nightly' (PyTorch)
.venv/bin/airlean dev hunt verify mlx                # every BUGS.md section A repro of MLX on every MLX build
.venv/bin/airlean dev hunt diff mlx0325 mlx-0.33.0   # the fuzz corpus on two builds
.venv/bin/airlean dev hunt run --libs mlx torch --nightly --hours 6
.venv/bin/airlean dev hunt report                    # out/results/hunt/index.html
```

- `hunt fetch LIB VERSION` installs one venv or build under
  `out/venvs/hunt/<lib>-<version>[-<commit>]` for `mlx`, `torch`, `tinygrad`, or `ggml` (`latest`
  asks PyPI, or `git ls-remote` tags for `ggml`; `nightly` and `<ver>.dev<YYYYMMDD>` use the PyTorch nightly index;
  a git commit builds MLX / tinygrad / ggml from source, and `ggml` also accepts a local build
  dir). A build is installed into a temporary folder and renamed into place with `manifest.json`:
  version, git commit when known, the sha256 of every installed distribution's RECORD and of
  every `.metallib`, the macOS build, the Metal compiler and the AIRLean commit. Nothing is ever
  installed into an existing build: fetching it again returns it, and a build whose RECORD files
  changed is refused.
- Disk: the hunt folder stays under `$AIRLEAN_HUNT_GB` GiB (default 10). After a fetch the least
  recently used builds are deleted until it fits; a build used in the last 15 minutes is kept. A
  fetch that cannot fit deletes its own build and exits 4. `hunt list` shows sizes and the total.
- `hunt verify LIB [--builds ID ...] [--ids ID ...]` runs each row's repro on each build through
  `airlean dev versions` and prints a row x build table. A run that timed out or printed a GPU error
  the machine's state can cause is repeated once the 1-minute load is below `$AIRLEAN_IDLE_LOAD`;
  only that run counts. A row is marked "fixed?" when the two newest builds did not reproduce it
  and an older one did: a suggestion, since a repro does not check that the bug's code path
  still runs.
- `hunt bisect REPRO OLD NEW [--lib {torch,mlx,tinygrad,ggml}] [--repo DIR]` searches PyTorch
  nightlies (for `torch`) or git commits (for `mlx`, `tinygrad`, and `ggml` with `--repo DIR`)
  from OLD to NEW for the two adjacent builds between which the repro's exit status changes;
  `--repeat K` counts a build as reproduced when any of K runs reproduced. The output is a range
  of builds with their commits, never a culprit.
- `hunt diff OLD NEW` (hunt build ids, bench venv names such as `mlx0325`, or venv folders;
  optional `--lib`) replays every fuzz op with seeds 0..N-1 (`--seeds`, default 2; `--ops`
  narrows it; `--findings FILE` adds the cases of fuzz findings files) on both builds and reports
  load failures, value regressions, improvements and other verdict changes. A change that
  involves a process death, a hang, an unknown error or a machine-caused GPU error is replayed on
  an idle machine and reported as flaky if the replay disagrees. `--bench PATTERN` also runs the
  matching bench cases on both builds, and `--target {inductor,mlx_jit,tinygrad,ggml}` (with
  `--only`, `--chunks`) diffs target suites (`out/results/hunt/target-diff-<target>-<old>-<new>.json`).
  Every change is a lead for triage, not a finding. Report:
  `out/results/hunt/diff-<old>-<new>.json`.
- `hunt run [--dry-run]` is one time-boxed pass for launchd or cron (under `caffeinate -i`): fetch the newest
  release (and with `--nightly` the newest PyTorch nightly); for a build no verify run has seen,
  verify it with the build before it, diff the two, and write the report. Steps that would start
  after `--hours` are listed as skipped; the next pass picks them up.
- `verify`, `bisect`, `diff` and `run` hold the GPU lock (`$AIRLEAN_GPU_LOCK`) for the whole
  command, so only one GPU job runs at a time.
- Every run and observation goes to `out/results/hunt/hunt.sqlite` with the AIRLean commit, the
  macOS build, the Metal compiler and the load.
- `hunt report` writes `out/results/hunt/index.html`: builds and disk, the fix-verification
  matrix, the latest diff changes, the runs. It names unreported bugs: keep it private.
- The weekly unattended `hunt run` and the other scheduled checks are in
  [scripts/README.md](../scripts/README.md#scheduled-runs).

## API fuzzer

```bash
.venv/bin/airlean dev fuzz --lib mlx --budget-minutes 30 --seed 1
```

Results accumulate in `out/results/fuzz/findings_<lib>.jsonl` and `summary_<lib>.md`; every
finding gets a minimal script in `out/results/fuzz/repros/` that reproduces it in a fresh
process. `--lib` accepts `mlx`, `torch`, or `candle`; `--python` fuzzes another interpreter,
`--ops` restricts to ops or families, and `--directed-shapes REC.jsonl` / `--directed-cmd ARG ...`
extract and mutate shapes from a recording (making `--lib` optional; `--oracle cross-framework`
also makes `--lib` optional). Additional `--oracle`
values include `views`, `exhaustive`, `call-order`, `fused-optim`, `random-ops`,
`layout-mismatch`, and `cross-framework`. The
CONFIRMED conditions are in [findings.md](findings.md#fuzzer-confirmed-conditions).

The cases run in a worker process. A worker that dies is restarted and its case replayed in
fresh processes. A case that runs longer than 300 s (1800 s while its candidate is triaged) is
taken as a hang: the worker is killed, the case is replayed with the 300 s eval limit
(`CASE_LIMIT_S["eval"]`, up to 3 times, stopping at the first hang), and the result is a SUSPECT
finding of category `hang (GPU work never completed)`. A death or
hang gets a known-bug label when a signature in `airlean/fuzz/triage.py` covers it.

A quarter of each op's cases in the `intify` class (such as `sum`, `cumsum`, `mean`, `matmul`, `addmm`,
convolutions, and scatter-add ops) use small-integer data whose sums
are exact in any order; their float outputs must equal the float64 reference bit for bit
(`Case.exact_ref`; tag `+int<R>` in the case description).

`--oracle special` (uses `lean/AIRLean/Fuzz/SpecialVal.lean`) fuzzes reductions, scans, sorts,
softmax / attention, pooling, norms and losses with one NaN, +-inf, -0 or subnormal at a
structural position of the op's axis (first, last, SIMD and tile boundaries, middle; tag
`+sv`), judged like `diff`. An op whose `OpSpec.nan_semantics` is `unspecified` reports
mismatches on NaN inputs only as SOFT `semantics`.

`--oracle determinism` runs each case 3 times on the GPU and compares the outputs bit for bit
(NaN payloads aside). A difference is a SUSPECT `nondeterminism` finding, never CONFIRMED; ops
with documented atomic float accumulation (`metamorphic.W_ATOMIC`) are skipped.

Fuzz workers run at the libraries' default precision: they do not inherit `MLX_ENABLE_TF32`,
`PYTORCH_MPS_FAST_MATH` or `TORCH_ALLOW_TF32_CUBLAS_OVERRIDE` from the shell
(`airlean/fuzz/driver.py` `PRECISION_ENV`), because the error bounds assume default precision.

### Metamorphic oracle

```bash
.venv/bin/airlean dev fuzz --lib torch --oracle metamorphic --budget-minutes 15
```

`--oracle metamorphic` compares the GPU against the GPU instead of against the float64
reference, so it still works when the reference is loose, or when the CPU backend shares the
bug or lacks the dtype. Each case runs the same op two or more times on inputs that are
related, and checks that the outputs are related in the same way
(`airlean/fuzz/metamorphic.py`):

| relation | what changes | outputs compared |
|---|---|---|
| `layout` | the same logical values in another memory layout: transposed (also column-major and torch `channels_last`), an offset slice of a larger buffer, strided, padded rows, a negative stride (MLX), a broadcast view. The bytes outside the view are NaN filler. | all outputs |
| `batch` | a sub-range of an axis the op treats independently (batch, rows, columns, heads, query rows), or that axis doubled with a copy | the matching slice |
| `widen` | int8/int16/uint8/uint16/int32/uint32 data cast to a wider int type | elements whose wide result fits the narrow output type |
| `identity` | pseudo-ops `id_*`: `x*1`, `x+0`, `-(-x)`, transpose twice, concatenate then split, gather with `arange`, scatter of a permutation then gather back | the two sides |

Which relations hold for an op is set by the table in `airlean/fuzz/metamorphic.py` (`OpSpec.metamorphic`),
together with the reason. Each relation also has an exactness class:

- `exact`: the op only moves, selects or compares values, does integer arithmetic, or applies
  a per-element function without rounding. A violation here can be CONFIRMED.
- `int`: exact for integer data only.
- `intify`: sums and matrix products. The float data are replaced by small integers so that
  every partial sum is exact in any order.
- `round`: float arithmetic, where kernels may legitimately round differently. A violation is
  never CONFIRMED by the relation itself; each variant goes through the standard differential
  triage instead.

The comparator treats NaN as equal to NaN, +0 as equal to -0, and float32/bfloat16 values below
the smallest normal number as equal. An exact violation is CONFIRMED only if it reproduces 3/3
on the GPU, no input contains NaN or Inf, the CPU backend satisfies the relation on the same
variants (or, if it cannot run them, the float64 reference judges a GPU variant wrong), and the
standalone repro reproduces it in a fresh process. Otherwise it is SUSPECT. Results go to
`findings_<lib>_meta.jsonl` / `summary_<lib>_meta.md`.

### Large-stride oracle (32-bit index overflow)

```bash
.venv/bin/airlean dev fuzz --lib mlx --oracle large-stride --ops sdpa,qmm --max-gb 4.5
python -m airlean.fuzz.large_stride --list                       # probes, strides, memory
.venv/bin/airlean dev fuzz --lib torch --oracle large-stride --python out/venvs/torch215/bin/python   # PyTorch MPS
```

`--oracle large-stride` (`airlean/fuzz/large_stride.py` for MLX, `large_stride_torch.py` for
PyTorch MPS) confirms 32-bit index overflows on the GPU instead of leaving them as static
SUSPECT reports of `python -m airlean.checks.overflow` ([analyses.md#overflow](analyses.md#static-32-bit-address-overflow-analysis-airleanchecksoverflow)). Each probe builds
a view of a 2-4.4 GiB zero buffer whose row, sequence, head or batch stride L is chosen from the
kernel's tile shape: the largest in-tile or per-step offset `mult * L` passes INT32_MAX or
UINT32_MAX by a few elements, while the paired control stride is the largest one whose offsets
all stay below. The data are small integers or 0/1 with analytic results, so every check is
exact; there is no float tolerance. MLX ops: `matmul`, `addmm`, `bmm` (`block_masked_mm`), `sdpa`,
`compile`, `sort`, `qmm` and `gather_qmm`; PyTorch ops: `sdpa`, `intmm`, `generic` and `qmm`,
the hand-written Metal kernels that take raw strides.

Each run is a fresh `os.setpriority` nice-20 process (avoids SIP stripping `DYLD_INSERT_LIBRARIES`), one at a time, after waiting while the 1-minute load
is above `$AIRLEAN_MAX_LOAD` (or `--max-load` when invoking `python -m airlean.fuzz.large_stride[_torch]` directly). A finding is CONFIRMED only when the trigger
stride gives a wrong result, the control stride is exact, the CPU stream or a small contiguous
copy of the same data is exact, a second fresh process gives the same wrong output positions,
and, for a layout whose wrapped address falls inside the buffer, a run that writes the right
values at the wrapped address is exact. Otherwise it is SUSPECT; an exact trigger is not
reported. Probes marked `expect="clean"` index in 64 bits or are guarded; a CONFIRMED result
there is a false positive. Probes that need more than `--max-gb` (default 4.5 GiB) are
skipped. CONFIRMED findings of known bugs carry a known-bug label (op `ls_<family>` in
`airlean/fuzz/known_bugs.py`, merged into `triage.KNOWN_BUGS`); an unlabelled CONFIRMED finding is a new bug. Results go to
`findings_<lib>_largestride.jsonl` / `summary_<lib>_largestride.md`.

### Boundary engine

```bash
.venv/bin/airlean dev fuzz --lib mlx --oracle boundary --budget-minutes 20 --python out/venvs/mlx0325/bin/python
python -m airlean.fuzz.boundary --list --lib torch       # limits, shape parameters, fixed offset cases
```

`--oracle boundary` (`airlean/fuzz/boundary.py`) sweeps every registered op over the sizes
where kernels change behaviour or cross a limit: 1024 threads per threadgroup, 32 / 64 KiB of
threadgroup memory, 16-bit fields, 2^24, 2^31 and 2^32 element or byte offsets, and grids of
more than 2^32 threads. The shape parameters are the size draws of the op's own generator, and
the memory of every case is estimated before it runs (`--max-gb`, default half of the free
memory, capped at 8 GiB). Half of the budget goes to each source:

- **size**: one size draw of the generator is pinned to a power of two or a neighbour
  (2^4 ... 2^22), the others stay small. The cases go through the differential oracle and its
  triage unchanged.
- **rows** (kind `boundary-rows`): a small case whose GPU output passes the float64
  reference is replicated R times along a new leading axis by stride-0 broadcasting, so the
  logical size crosses a limit while the inputs stay a few KiB. R runs through 2^16+1, 2^20+1,
  2^24+1, 2^27+1 and the smallest counts whose last row starts past 2^31 - 1 or 2^32 - 1
  elements or bytes. At each R the output rows are compared with the small case's output.

A rows finding is CONFIRMED only if rows at R are wrong
against the reference (or the GPU raises a library-internal error), the largest smaller R that
ran is right, the CPU backend at R is right, and a second fresh process gives the same first
wrong row. A documented size check, an out-of-memory error or an `OverflowError` at R is
`rejected-at-limit`, not a finding. Known bugs are labelled from `ROW_KNOWN` in `airlean/fuzz/boundary.py`.
Results go to `findings_<lib>_boundary.jsonl` and `summary_<lib>_boundary.md`.

## `airlean dev fuzzsan`

```bash
.venv/bin/airlean dev fuzzsan --lib mlx --ops softmax,sort --cases 12
```

`fuzzsan` runs the fuzzer's edge-case generators (tile-boundary sizes, partial tiles,
non-contiguous views, special values) under the recorder and analyses the launches with both
stages: it finds undefined behaviour that does not change the output.

## `airlean dev fuzz-model`

```bash
.venv/bin/airlean dev fuzz-model --format both --timeout 30 -- .venv/bin/python load_model.py
```

`fuzz-model` mutates safetensors and GGUF model files (`--format {safetensors,gguf,both}`,
`--out`, `--timeout`, `--json`) and runs the supplied loader command against each mutated file
to detect crashes, hangs, or out-of-bounds memory accesses in model loaders.

## Exit status of the tool commands

A name that selects nothing exits 2 before anything runs, and the message lists the valid
names: `regress --only` (workloads), `fuzz --ops` (for the supervised oracles such as `diff`,
`metamorphic`, `large-stride`, `boundary`, `special`, `determinism`), `fuzzsan --ops` (ops),
`suite record` (test files in the test folder), and a `regress --fixed-air` version that is
not built. A runner that crashes exits 4, never 0: a test file or workload or fuzzsan op that
could not be recorded, a fuzz worker that dies before its first case or with a Python error
or more than 50 times, a crash triage that fails, a large-stride probe that could not run, or
a library that `--python` cannot import. `suite analyze`, `fuzzsan`, `fuzz-model`, and `fuzz`
with `--directed-shapes` or direct-finding oracles (`fused-optim`, `random-ops`, `layout-mismatch`,
`cross-framework`) exit 1 on a CONFIRMED/DEFINITE finding; the other `fuzz` oracles report
findings in the summary and exit 0.

Developer tools that remain scripts: `scripts/fuzz_versions.py` (re-run repros under several
interpreters), `scripts/hw_profile.py` and `scripts/sync_hw_profiles.py` (measure hardware probes,
write declarative profiles under `airlean/hw/profiles/`, and sync `HwProfiles.lean` + `docs/compat.md`),
`scripts/make_regression_fixtures.py`, `scripts/parse_crosscheck.py` (the Lean AIR
parser `airparse --json` by default, or `--parser ref`, against llvmlite on a folder of `.ll`
files), `scripts/arch_lint.py` (`MAX_PARTIAL_DEFS = 0`), and `scripts/prepublish_audit.py` (local paths,
private names, secrets and e-mail addresses across working trees, archives/`.gz`, or `--git-ref`, with
`--fail-on-leads`). `scripts/preflight.sh` bundles these checks with `sync_hw_profiles.py --check`,
`lean_forbidden.py`, and `AxiomAudit.lean`. CI workflows live in `.github/workflows/ci.yml` (`route`
with an `ubuntu-latest` fast path for docs/packaging/SBOM/Homebrew PRs; `Checks, recorder & fuzzer
(no GPU)` on a single `macos-26` VM — running the Python 3.13 fast test suite and conditional
`Recorder sanitizers` when `recorder_changed == 'true'` — plus the lightweight `ubuntu-latest`
`Tests (py3.13)` status gate), `.github/workflows/retry-macos-queue.yml`, `.github/workflows/lean-cache.yml`
(`main`-branch `macos-26` Lean executable cache warming when `lean/**` changes), `.github/workflows/lean.yml`
(`build` on `ubuntu-latest`: `lean_forbidden`, `lake build`, `AxiomAudit.lean`, `leanchecker`,
`lean_interp_crosscheck.py`, and 8-mutant `lean_mutants.py --proof-only` across 7 deciders; plus
`mutants-weekly` on `macos-26` for the full mutant campaign), and `.github/workflows/release.yml`.

## Tests

```bash
.venv/bin/python -m pytest -m "not gpu and not corpus and not slow"   # what CI runs
.venv/bin/python -m pytest -m gpu                                      # needs a Metal device
```

Markers: `gpu` (Metal device), `corpus` (local data that is not committed: the paths given to
the marker, `@pytest.mark.corpus(path, ...)`, by default `out/cache/air/mlx-head/ll`), `slow`
(more than ~30 s), `toolchain` (`xcrun metal`), `lean` (`lake`), `golden` (verdict snapshots,
part of the fast suite). Tests whose requirement is missing are skipped automatically
(`tests/conftest.py`); a test does not skip itself for missing data, so `-m "not corpus"` leaves
out every test that needs some. The test session builds `airlean-bin` (the 12 runtime subcommands)
before the first test, and a test that needs a test-only helper builds `airlean-test`.
`scripts/preflight.sh` runs the fast suite with `--durations=25` and warns about each test over
30 s: mark it `slow`.

Random kernels (`tests/airsmith.py`): UB-free MSL kernels generated from a seed, checked by two
oracles: the evaluator reports nothing, and stage D finds no difference from the GPU on the
same AIR. `generate(seed, ext=True)` adds threadgroup trees and exchanges in loops behind
barriers, SIMD and quad operations, and atomics with order-independent results.
`plant(program, kind)` inserts one defect of a known kind (out of bounds, missing barrier,
uninitialised threadgroup read, divergent barrier, signed overflow into an address, division by
zero) with a clean twin; `reduce()` delta-debugs a program while a predicate holds.
`tests/symb/test_airsmith.py` runs a few seeds and every defect kind in seconds; the long runs are

```bash
nice -n 20 .venv/bin/python scripts/airsmith_run.py fuzz --minutes 10 --out /tmp/airsmith [--ext] [--wide]
nice -n 20 .venv/bin/python scripts/airsmith_run.py planted --seeds 20
nice -n 20 .venv/bin/python scripts/airsmith_run.py diff --mode opt|fast|emi --count 1000 --minutes 50 --out /tmp/airsmith-diff
```

`fuzz` writes `results.jsonl`, keeps the source of every program with a finding, a mismatch or
an error, and its reduced form (`seedN.min.metal`). Mismatches are triaged in
[apple-gpu.md](apple-gpu.md) §4.11. `planted` prints the table of [benchmark.md](benchmark.md)
"Planted defects". `diff` is compiler differential testing: each program built at other `-O`
levels (`opt`), with fast math on and off (`fast`) or with equivalence-modulo-inputs changes
(`emi`) must give the GPU output of its base build; a judged miscompile is reduced and written
as a triage draft under `--out`. The nightly 10-minute run is one of the
[scheduled runs](../scripts/README.md#scheduled-runs).

## Releasing

Checklist before pushing a `vX.Y.Z` tag:

1. **Version and changelog** (checked by `tests/cli/test_packaging.py::test_version_synced_across_metadata`):
   update `pyproject.toml` (`project.version`), `lean/lakefile.toml` (`version`), and
   GitHub Release notes (version, release date, and any changes to findings), then
   run `uv lock`.
2. **Local hardware gates (Apple silicon Mac):**
   ```bash
   python3 scripts/lean_forbidden.py lean
   (cd lean && lake build && lake env lean AxiomAudit.lean)
   scripts/preflight.sh
   .venv/bin/python -m pytest -m gpu
   scripts/gpu_gate.sh
   .venv/bin/python scripts/ledger.py
   .venv/bin/python scripts/prepublish_audit.py --fail-on-leads
   ```
   Confirm zero failures and zero unexpected verdict moves (`scripts/preflight.sh` already runs
   `lean_forbidden.py`, `AxiomAudit.lean`, `scripts/arch_lint.py` (`MAX_PARTIAL_DEFS = 0`),
   `scripts/sync_hw_profiles.py --check`, and `prepublish_audit.py`; the standalone
   `prepublish_audit.py --fail-on-leads` run adds `--fail-on-leads`).
3. **TestPyPI dry run:** configure PyPI and TestPyPI Trusted Publishing (OIDC) for
   `qwopqwop200/AIRLean` / `.github/workflows/release.yml` (environments `testpypi` and `pypi`),
   trigger `release.yml` via `workflow_dispatch`, install the wheel in a fresh venv outside the
   checkout, and verify `airlean doctor --probes` and `airlean selftest`.
4. **Tag and publish:**
   ```bash
   git tag -a vX.Y.Z -m "AIRLean vX.Y.Z"
   git push origin vX.Y.Z
   ```
   For stable `v1.Y.Z` releases, update the floating `@v1` tag for the in-repo composite action
   (`action.yml`, [docs/ci.md](ci.md)) and in the separate `qwopqwop200/airlean-action` repository.
   `release.yml` builds and verifies the reproducible `py3-none-macosx_15_0_arm64` wheel
   (`build_wheel.py --verify-reproducible`, wheel-only on PyPI so unsupported platforms fail at
   resolution time), checks it with `twine check --strict` and `prepublish_audit.py dist`, runs
   `preflight` + `leanchecker` + `lean_interp_crosscheck.py`, packages the VS Code `.vsix`
   extension, updates the Homebrew formula via `update_homebrew_formula.py` (`release-meta/airlean.rb`),
   generates a CycloneDX 1.5 SBOM + `SHA256SUMS.txt`, and publishes to PyPI and GitHub Releases
   with build provenance (`SHA256SUMS.txt` and build provenance cover both `dist/*` and
   `release-meta/*`) and SBOM attestation (`actions/attest` `v4.1.0`, targeting `dist/*`; verify
   with `shasum -a 256 -c SHA256SUMS.txt` and `gh attestation verify airlean-*.whl --repo qwopqwop200/AIRLean`).

---

## Differential tests of the Lean evaluator

The Lean evaluator (`leaneval`) must compute what the Python reference interpreter
(`tests/sem_ref/`) computes, launch for launch, or the difference must be explained: a Lean bug,
an interpreter bug, or a documented model choice. `tests/leandiff.py` makes this testable: it
exports launches the interpreter ran as self-contained **cases**, runs any evaluator on them and
prints the first divergence per case.

This test is the only link between the two: nothing here is proved.

```bash
python tests/leandiff.py collect --airsmith 25        # a corpus in out/leandiff/ (not committed)
# First extract tests/data/leandiff.tar.gz (or use leandiff.corpus_dir() in Python):
python tests/leandiff.py compare --exe "lean/.lake/build/bin/airlean-bin leaneval" out/leandiff-extracted
python tests/leandiff.py compare --exe "python tests/leandiff.py eval --no-steps" out/leandiff-extracted
python tests/leandiff.py subset out/leandiff out/leandiff-extracted   # pick the committed subset
python tests/leandiff.py refresh out/leandiff-extracted               # record the interpreter's results again
```

`compare` prints, per case, the first difference, then counts of agreeing, diverging, inexact,
unsupported and failed cases; it exits 1 when a case diverges or fails. `leaneval` takes
`--rcp FILE`, the GPU's reciprocal table (`airlean.lean.monitor.rcp_file()`), for fast fp32 divisions,
and `--math FILE` for measured transcendental math tables.

### Tests

- `tests/lean/test_leandiff.py::test_lean_evaluator_on_the_committed_cases` (marker `lean`) runs
  `leaneval` on `tests/data/leandiff.tar.gz` (extracted on demand by `leandiff.corpus_dir()`; always skipping `idx_fast_exp-7d2223629c`, which is
  checked separately via `leaneval --finder` for its line-70 DEFINITE `oob-write` under `SpecUlp`
  interval soundness): no case may diverge or fail, and findings must be compared with 0 undecided;
  when the GPU's reciprocal table (`airlean.lean.monitor.rcp_file()`) is present at least 92 cases must
  agree (0 unsupported), and without it at least 91 must agree (at most 1 unsupported). Run it
  with `pytest -m lean tests/lean/test_leandiff.py`.
- `test_committed_cases_replay_in_the_interpreter` checks that the interpreter still gives each
  committed case's recorded results (skipping `idx_div-d670b59f5f` only when `airlean.lean.monitor.rcp_file()` is absent, since it needs the measured GPU reciprocal table). A change to the interpreter that changes a value, a finding
  or the trace fails there; when the change is intended, run `refresh` in the same commit. Step
  counts are left out of that test (`eval --no-steps`): they can change with the interpreter's
  accounting while nothing it reports does. They stay in the cases for `leaneval`; when its
  `compare` reports a step divergence, run `refresh` first to see whether the recorded count was
  stale.
- The committed results are the interpreter's without the GPU's math tables
  (`tests/sem_ref/mathtab.py`), so they are the same on every machine. A `refresh` or `collect`
  on a machine with the tables records tabled values; record those cases again with
  `mathtab.tables` returning None.

### Where cases come from

`AIRLEAN_LEANDIFF=DIR` makes every `run_dispatch` call of a pytest run (both
`sem_ref.run_dispatch` in `tests/sem_ref/machine.py` and `airlean.lean.stageb.run_dispatch`) export its launch into `DIR`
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

`tests/data/leandiff.tar.gz` holds a small committed subset (under 1 MiB uncompressed across 93 cases; `subset`
picks the smallest case of each kernel, at most 24 KB each and 700 KB in all, in turn from each
test file and airsmith mode, plus hand-added cases).

### Case format (version 1)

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
`tests/lean/test_lean_case.py` pins it to `_case(aliasing=True)`).

**The finder's case.** `_case(stored=True)` (never written by an export) is the case stage B
runs on; `leaneval` builds it itself from the launch (`lean/AIRLean/Rec/FinderCase.lean`) and
`tests/lean/test_lean_finder_case.py` pins it to the Python form. It has stored pointers (`slots`)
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

### The evaluator's protocol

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

### The Lean evaluator

`leaneval` (`cd lean && lake build airlean-bin`, `lean/Cmd/LeanEval.lean`) parses the case's AIR with
the Lean parser and runs it with `Sem.Eval`, `Sem.GroupEval`, `Sem.EvalDriver` and the concrete
primitives `Sem.Concrete` (`lean/AIRLean/Sem/Concrete.lean`), under the stage B finder
`Sem.Finder` (`lean/AIRLean/Sem/Finder.lean`, [lean.md](lean.md)). It gives `threadgroups`,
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
