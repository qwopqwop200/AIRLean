# How AIRLean's own results are checked

AIRLean's first rule is no false positives ([findings.md](findings.md)). This page lists the
checks that hold the tool to it and their current results, each with the command that
reproduces it. Library setup for the GPU runs: [reproduce.md](reproduce.md). Results are from
an Apple M4 Pro under macOS 27.2; runs on the GPU depend on the chip ([compat.md](compat.md)).

## Proof hygiene

Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable built from the proofs
([lean.md](lean.md)). Two checks keep the proofs free of shortcuts; CI and the fast suite run both.

```bash
python3 scripts/lean_forbidden.py lean                  # prints "clean: N Lean files", exit 0
cd lean && lake build && lake env lean AxiomAudit.lean  # no axiom beyond propext, Classical.choice, Quot.sound
```

## Lean re-check of the known findings

Every CONFIRMED or DEFINITE finding of the known bugs, re-checked with Lean as the only decider.
Latest full re-detection run: 2026-12-16 on public `main` commit `797523e03dfc`, with Lean deciding every CONFIRMED and DEFINITE tier (`docs/bench/results.jsonl`; subsequent golden additions such as `kernels_stage8` and `B-torch201745` are tracked in the snapshot table below).

| source | findings | confirmed | SUSPECT by design | refuted | lost |
|---|---|---|---|---|---|
| golden cases (regression fixtures, `tests/kernels` cases) | 28 | 27 | 1 | 0 | 0 |
| GPU gate | 36 | 35 | 1 | 0 | 0 |
| benchmark cases (fuzz) | 6 | 6 | 0 | 0 | 0 |
| **total** | **70** | **68** | **2** | **0** | **0** |

The two SUSPECT findings are one bug (B-mlx4430's `oob-write`, as fixture and gate case), kept
SUSPECT on purpose: a fault after an out-of-bounds store, which the hardware may redirect to a
neighbouring buffer ([SUSPECT by design](findings.md#suspect-by-design)). The launch keeps its
other DEFINITE findings, so every known bug that was re-run keeps a CONFIRMED or DEFINITE
finding. The 30 gate controls stay clean. Counting: one finding where it is produced; the gate's
copies of golden fixtures and per-launch repeats of a finding are not counted again.

To reproduce, run the three sets with every verdict request logged (`AIRLEAN_VERDICT_DUMP`,
[usage.md](usage.md)) and compare the tiers with the committed snapshots:

```bash
export AIRLEAN_VERDICT_DUMP=verdicts.jsonl
pytest tests/test_golden.py tests/test_report_groups.py   # golden cases: every snapshot unchanged (do not use golden_update.py, which overwrites snapshots)
scripts/gpu_gate.sh                                       # GPU gate (about 26 min)
python -m airlean.bench --out r.jsonl                     # benchmark cases with an automated path
```

## Snapshots of verdicts

A change that moves a tier, a finding, a not-analysed reason or the exact-input flag fails one
of these, and an intended change is listed under "Changes to findings" in
[CHANGELOG.md](../CHANGELOG.md).

| snapshot | what | command | output when nothing moved |
|---|---|---|---|
| golden (`tests/golden/`) | 13 cases (regression fixtures, hazard traces, `tests/kernels`, `kernels_stage8`) and 3 report texts, no GPU | `pytest tests/test_golden.py tests/test_report_groups.py` | all passed (part of the fast suite) |
| GPU gate (`tests/golden/gpu/`) | 55 cases: 25 bug cases and 30 controls of the benchmark, run through the analysis stages (4 optional-venv cases run with `--include-optional`) | `scripts/gpu_gate.sh` | `55 case(s): 0 could not run ; 0 differ from the committed snapshots` |
| ledger (`tests/golden/ledger.json`) | 4 small inference runs (MLX, PyTorch MPS, llama.cpp) | `python scripts/ledger.py` | `no difference from the committed ledger` |

## Test suite

6,309 tests in 342 files: 5,515 in the fast suite (no GPU, no corpus, not slow),
652 that need a Metal device, 137 slow and 62 that need the downloaded corpus. Count them with
`AIRLEAN_PRIVATE_BUGS= pytest --collect-only -q [-m MARKERS]`.

```bash
pytest -q -m "not gpu and not corpus and not slow"   # the fast suite
pytest -q -m gpu                                     # on a Mac with a GPU
```

## Benchmarks

Re-detection and the real-workload FP sweep were re-run on 2026-12-16 at public `main` commit
`797523e03dfc` with Lean deciding every CONFIRMED and DEFINITE tier. The held-out historical run
was frozen on 2026-12-13 across the historical upstream builds. Method, limits and per-case
tables: [benchmark.md](benchmark.md).

- **Re-detection** (bugs AIRLean found itself, so a regression rate, not recall): 30 of 42
  re-detected (0.71, Wilson 95% 0.56-0.83). Controls: 30 cases, 0 CONFIRMED or DEFINITE findings
  (28 judged; rule of three: at most 10.7% per control).
  `python -m airlean.bench --summary docs/bench/results.jsonl` prints it from the committed run.
- **Held-out upstream bugs** (fixed upstream in llama.cpp, MLX and PyTorch, chosen without
  AIRLean): recall 17 of 55 (0.31, Wilson 95% 0.20-0.44); most misses are wrong values with no
  invalid access or race, which AIRLean does not claim to find. On the fixed side, 1 false
  positive in 52 analysed controls (H-mlx4650, a binding offset; fixed since, kept by
  `tests/test_sem_extent.py`).
  `python -m airlean.bench_hist --summary docs/bench/hist-results.jsonl` prints it.
- **Real workloads**: `airlean check` with default settings on 14 small MLX, PyTorch and
  llama.cpp runs (12,927 launches; 4,316 full exact-input, 7,609 represented, 305 Apple code,
  198 sampled, 49 generated-input, 4 unsupported construct, 0 time-limited): 0 false positives
  (the MLX 0.32.4 DEFINITE finding is the known upstream bug mlx#4772, fixed in MLX 0.32.5).
  `python scripts/fp_sweep/run.py` reruns it.

## False-positive policy

- When AIRLean cannot be sure, it reports SUSPECT, which does not count as a bug. A finding is
  CONFIRMED or DEFINITE only when a Lean checker decides it.
- A reported false positive comes before other work: the finding's kind is demoted to SUSPECT
  within the release, the cause is fixed in the analysis or the rules, never by filtering one
  kernel name ([findings.md](findings.md#false-positive-reports)).
- Every false positive found so far has a row in [BUGS.md](../BUGS.md) section C and a test
  that keeps it removed (`tests/test_regression_fp.py`; `tests/test_bugs_map.py` checks that
  every row names an existing test).
- A new library bug enters BUGS.md only after the checks of
  [findings.md](findings.md#confirming-a-new-finding): a repro in a fresh process on the latest
  release, the fixed-kernel comparison, an upstream search and the root cause.
