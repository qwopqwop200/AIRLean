# Scheduled runs

`scripts/scheduled.py` runs AIRLean's long-running checks unattended on a Mac with an Apple GPU
via macOS `launchd`, using the job template `scripts/launchd/airlean.scheduled.plist`. The
template is opt-in and must be installed manually (see
[Installing the launchd job](#installing-the-launchd-job)); all results stay local to the machine.

## Jobs

Each start runs the jobs that are due, in this order:

| Job | Due | Chunks |
|---|---|---|
| `apple` | once per macOS build and Metal compiler | `airlean doctor --probes`; hardware facts drift (`research/run_probes.py --compare --fast`); airsmith for 30 minutes from seed 0; the GPU gate's diffexec cases; the boundary engine through PyTorch MPS on the newest PyTorch hunt build (`fuzz --oracle boundary`, 30 minutes) |
| `nightly` | once a day | the suite without the GPU tests (`-m "not gpu"`: slow, corpus and Lean tests included); `airparse` vs `llvmlite` check; Lean adversarial soak; Lean mutant checks (`scripts/lean_mutants.py`); `leandiff` collect + compare; airsmith for 10 minutes on seeds new each day; the GPU gate, one case per chunk |
| `gpu-suite` | once per ISO week | each test file with GPU tests (`-m gpu`) under the self-coverage tracer (failing on unexpected skips outside `tests/skip_baseline.json["gpu"]`), then the self-coverage report |
| `canary` | once per ISO week | `airlean hunt run` for the newest MLX release and for the newest PyTorch nightly (fetch, fix verification, version differential, hunt report); then `airlean check` of `examples/mlx_oob.py`, `torch_oob.py` and their fixed twins with the newest hunt build of each library: the bug must be found (exit 1) and the twin must be clean (exit 0) |

The `apple` job watches Apple's code across macOS and Metal compiler updates: the probes of
`doctor`, hardware facts drift (`research/run_probes.py --compare --fast`), the gate's diffexec
cases, airsmith, and the boundary engine over PyTorch's MPS ops. Its airsmith results of each
toolchain are kept in `out/results/scheduled/airsmith/toolchain-<macOS_build>_<Metal_compiler>/`,
so the seeds of an update can be compared with those of the build before. There is no harness
over MPS and MPSGraph themselves yet.

## Rules every run follows

- **Load.** A chunk starts only while the 1-minute load average is at or below `--max-load`
  (default: the core count). It waits; the gate and airsmith get the same limit.
- **GPU lock.** A GPU chunk holds the local hunt GPU lock (`$AIRLEAN_GPU_LOCK`, default
  `out/venvs/hunt/gpu.lock`), so it never runs next to `airlean hunt` or another GPU chunk.
  `airlean hunt` inside such a chunk sees `AIRLEAN_GPU_LOCK_HELD` and does not wait for the lock
  its parent holds. Long work is split so that no chunk holds the lock for long: the gate runs one
  case per chunk and the GPU suite one test file per chunk. A `hunt run` chunk may take longer
  the first time it meets a new build (it runs every repro of the library on it).
- **Time and power.** No chunk starts after `--hours` (default 7), or on battery power when
  `--require-ac` is passed (enabled in the `launchd` plist). Each chunk has a time limit once the
  local GPU lock is acquired and is killed with its process group when it passes it.
- **Disk.** No chunk starts with less than `--min-free-gb` free (default 30). Each chunk runs with
  its own `TMPDIR`, deleted when it ends; recordings go there (`check --out`, the gate's and the
  bench's working folders, pytest's `tmp_path`), so a killed chunk leaves nothing behind. The
  report gives the size of `out/recordings` before and after. Reports and airsmith result folders
  are pruned to the last 60 by name; `launchd.log` is cut to its last MiB.
- **Nothing leaves the machine.** The run writes `out/results/scheduled/reports/<date>-<time>.md`
  and shows a macOS notification when a chunk failed. It posts, mails and pushes nothing. The
  `canary` downloads the new library builds (PyPI and the PyTorch nightly index), as
  `airlean hunt fetch` does.

A chunk that did not start (time window, battery under `--require-ac`, or disk; high load waits
until load drops or the time window expires) stays due: the next start resumes the job where it
stopped, with the chunks that have not run in the current cycle. A chunk that ran — including one
marked `not run` because a required hunt build is missing — counts as run whether it passed or
not, with any failure recorded in the report. `out/results/scheduled/state.json` holds, per job,
the cycle and the chunks run in it.

## The report

One table per job: chunk, result (`ok`, `failed (exit N)`, `timed out`, `not run` with the reason,
`skipped` with the reason) and seconds. The output tail of every failed chunk follows (40 lines),
and of chunks whose output is the result: the pytest summary line, airsmith's count of programs
with a finding or mismatch, the self-coverage summary, the last lines of `hunt run` and `check`.
Everything a chunk reports is a lead to check by hand, as in [findings.md](findings.md); nothing
here adds to BUGS.md. After a person has checked a canary run, its library versions can go into
the "Libraries" table of [compat.md](compat.md).

Self-coverage uses the standard library's `sys.monitoring`: the lines of `airlean/` that
ran in the pytest process, over the executable lines of each module. Work done in child processes
(GPU workers, recorded programs) is not counted, so it is a lower bound. It is a report, not a
gate (separately, `gpu-suite` fails if a GPU test is unexpectedly skipped outside
`tests/skip_baseline.json["gpu"]`).

## Try it

```bash
.venv/bin/python scripts/scheduled.py --dry-run          # what is due and each command; changes nothing
.venv/bin/python scripts/scheduled.py --only canary      # run one job now, if it is due
.venv/bin/python scripts/scheduled.py --only nightly --force --hours 1
```

`--force` runs a job even when it already ran in this cycle.

## Installing the launchd job

```bash
cd /path/to/checkout
mkdir -p out/results/scheduled
sed -e "s|@REPO@|$PWD|g" -e "s|@HOME@|$HOME|g" scripts/launchd/airlean.scheduled.plist \
    > ~/Library/LaunchAgents/local.airlean.scheduled.plist
launchctl bootstrap gui/$(id -u) ~/Library/LaunchAgents/local.airlean.scheduled.plist
```

The job starts at 01:30 under `caffeinate -i` (no idle sleep while it runs) with `--require-ac`
(skips chunks if running on battery), `Nice` 20, and low-priority I/O. If the Mac was asleep at
01:30, launchd starts it on wake (skipping if unplugged). To share the GPU lock with other local
work, set `AIRLEAN_GPU_LOCK` in `EnvironmentVariables`. Remove it with
`launchctl bootout gui/$(id -u)/local.airlean.scheduled` and delete the file.
