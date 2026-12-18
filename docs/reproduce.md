# Reproducing the results

Three levels: a few minutes without a GPU, one bug at a time, and the full benchmark (about
half an hour on an Apple silicon Mac once the library versions are installed). Commands run
from the repository root with the `.venv` of the [quick start](../README.md#quick-start),
installed with `-e ".[test]"` for level 1. The reference machine is an Apple M4 Pro (48 GB),
macOS 27.2; the claim table below marks the results that depend on the chip.

## Level 1: GPU-free tests

```bash
.venv/bin/python -m pytest -q -m "not gpu and not corpus and not slow"
```

This runs the evaluator, the parser, the finding rules, the false-positive regressions
(BUGS.md section C), the golden verdicts and the benchmark's bookkeeping, without a GPU, other
library versions or recordings. The test session builds the Lean executables first if they are
not current. Expected: the summary line reports only `passed`, `skipped` and `deselected` (a
skipped test names what is missing, for example the Metal toolchain).

The benchmark cases that need no GPU replay the committed regression fixtures through the
evaluator:

```bash
.venv/bin/python -m airlean.bench --cases '*/fixture,C-fixture-*'
```

Expected: the 8 bug fixtures `detected` (DEFINITE), the 7 fixed-kernel controls `clean`,
exit 0, in about two minutes.

## Level 2: one bug at a time (`triage/*/repro.py`)

Most folders under [triage/](../triage/) hold a `repro.py` (ggml C repros use `run.sh`) that uses
the library's public API in a fresh process and checks the symptom against an independent
reference (float64 NumPy, the CPU backend, or the fixed kernel). Run it with an interpreter that
has the library version
[BUGS.md](../BUGS.md) names; it needs no AIRLean install. For ml-explore/mlx#4966 (exclusive
scans on non-contiguous inputs):

```bash
python3.12 -m venv /tmp/mlx0325 && /tmp/mlx0325/bin/pip install mlx==0.32.5 numpy
/tmp/mlx0325/bin/python triage/mlx-scan-exclusive-inplace/repro.py     # REPRODUCED, exit 1
```

Every repro follows one exit contract (`airlean/repro/contract.py`): **1** the bug reproduced,
**0** it did not (for example on a fixed version), **2** the repro cannot run here (library or
version missing, not enough memory, no GPU, or an uncaught exception). The last line of the
output says which (`REPRODUCED`, `NOT REPRODUCED`, `CANNOT RUN: ...`). Some folders also keep
the outputs captured per version (`output_<lib><version>.txt`) to compare with.

`airlean repro known` runs the user-level reproductions of BUGS.md section B with MLX 0.32.4
and PyTorch 2.9.1 in `.venv`, each in a fresh process; `airlean versions REPRO` runs one repro
under several interpreters ([developer.md](developer.md#known-bug-regression-and-fixed-kernel-comparison)).

## Level 3: the full benchmark

`python -m airlean.bench` runs every case of `airlean/bench.py` (the bugs of BUGS.md and the
controls) in the interpreter of its library version. A missing interpreter makes its cases
`skipped-unavailable`, so a partial setup still runs the rest.

### Interpreters

The benchmark finds them at fixed paths (`airlean.bench.VENVS`). Their package versions, as
`pip freeze` printed them on the reference machine, are in [scripts/venvs/](../scripts/venvs/):

| bench key | path | libraries | requirements |
|---|---|---|---|
| `mlx0324`, `torch291` | `.venv` | AIRLean, MLX 0.32.4, PyTorch 2.9.1 | `scripts/venvs/venv.txt` |
| `mlx0325` | `out/venvs/mlx0325` | MLX 0.32.5 | `scripts/venvs/mlx0325.txt` |
| `torch215` | `out/venvs/torch215` | PyTorch 2.15.0 | `scripts/venvs/torch215.txt` |
| `torchnightly` | `out/venvs/torchnightly` | PyTorch 2.17.0.dev20261209 | `scripts/venvs/torchnightly.txt` |
| `tinygrad` | `out/venvs/tinygrad` | tinygrad 0.14.0, PyTorch 2.15.0 | `scripts/venvs/tinygrad.txt` |
| `mlxmain` | `out/venvs/mlxmain` | MLX main b38ebf4, built from source | `scripts/venvs/mlxmain.txt` |
| `mlxmain_irfftfix` | `out/venvs/mlxmain_irfftfix` | the same with one fix patch | `scripts/venvs/mlxmain_irfftfix.txt` |
| `ggml` | `out/build/llama.cpp-b13115`, driven from `.venv` | llama.cpp b13115 | build commands in `airlean/targets/ggml.py` |
| `candle` | `$AIRLEAN_CANDLE_BIN` or `out/build/candle/target/release/candle-airlean`, driven from `.venv` | candle 0.11.1 (optional) | Rust build (`airlean/targets/candle.py` for the bench binary; fuzzer bridge in `airlean/fuzz/candle_bridge/`, built under `out/build/candle_bridge/release/`) |

The interpreters other than `.venv` need no AIRLean install: the benchmark puts the repository
on `PYTHONPATH`.

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[test]" -r scripts/venvs/venv.txt
for v in mlx0325 torch215 tinygrad; do
  uv venv --python 3.12 out/venvs/$v
  uv pip install --python out/venvs/$v/bin/python -r scripts/venvs/$v.txt
done
uv venv --python 3.12 out/venvs/torchnightly
uv pip install --python out/venvs/torchnightly/bin/python --prerelease allow \
    --index-strategy unsafe-best-match -r scripts/venvs/torchnightly.txt
```

PyTorch removes old nightly wheels from its index. If `2.17.0.dev20261209` is gone, a later
nightly is a different library version, and the controls on it are not the measured ones.

MLX main and its patched build (a C++ build of a few minutes each; needs CMake):

```bash
git clone https://github.com/ml-explore/mlx out/build/mlx-main
git -C out/build/mlx-main checkout b38ebf459895a8b93880340d613ee4815b176cb1
for v in mlxmain mlxmain_irfftfix; do
  uv venv --python 3.12 out/venvs/$v
  uv pip install --python out/venvs/$v/bin/python -r scripts/venvs/$v.txt
done
uv pip install --python out/venvs/mlxmain/bin/python ./out/build/mlx-main
git -C out/build/mlx-main apply "$PWD/triage/mlx-irfft-bluestein-dc-imag/patch_main.diff"
uv pip install --python out/venvs/mlxmain_irfftfix/bin/python ./out/build/mlx-main
git -C out/build/mlx-main checkout -- .
```

llama.cpp b13115 for the ggml cases: the `git clone` and `cmake` commands at the top of
`airlean/targets/ggml.py`. The real-recording ledger (`scripts/ledger.py`) also needs
`stories15M-q4_0.gguf` in `out/targets/llamacpp/models/` (the `tinyllamas/` file of the
`ggml-org/models` repository on Hugging Face).

### Running

```bash
nice -n 20 .venv/bin/python -m airlean.bench --out results.jsonl          # everything
.venv/bin/python -m airlean.bench --summary results.jsonl                 # the summary again
.venv/bin/python -m airlean.bench --summary results.jsonl --markdown      # with per-case tables
```

The whole run takes about 30 minutes on the reference machine; cases that need more than 8 GB
of memory are skipped. [benchmark.md](benchmark.md) explains the summary. To check a setup
before the full run, a subset of about two minutes:

```bash
.venv/bin/python -m airlean.bench --cases 'B-mlx4772,B-mlx4966,B-torch207900,C-mlx4966-main,C-torch200266-nightly,C-regress-mlx-softmax_rows'
```

Expected: every `B-` case `detected` (patterns match bug ids as well as case ids/globs, so the
`/fixture` twins run too), the three controls `clean`, `0 CONFIRMED/DEFINITE findings` on the
controls, exit 0. It uses `.venv`, `mlx0325`, `mlxmain` and `torchnightly`.

## Claims and how to check them

| claim | command | expected output | depends on the chip |
|---|---|---|---|
| No CONFIRMED or DEFINITE finding on the controls (README: "zero-false-positive bug finder" / "zero false positives across the benchmark") | `.venv/bin/python -m airlean.bench --cases 'C-*'` | `0 CONFIRMED/DEFINITE findings` on the controls, exit 0; a few controls are `not-analysed` (Apple kernels on PyTorch 2.9.1) | partly: some controls rely on M4 lock-step and flush behaviour |
| The benchmark's re-detection rate ([benchmark.md](benchmark.md)) | `.venv/bin/python -m airlean.bench` (level 3) | the summary of [benchmark.md](benchmark.md); [validation.md](validation.md#lean-re-check-of-the-known-findings) gives which earlier verdicts Lean confirms | yes for a few cases (races, lock-step) |
| Known upstream bugs found unaided (README, BUGS.md section B) | `.venv/bin/airlean repro known` (MLX 0.32.4, PyTorch 2.9.1 in `.venv`) | `REPRODUCED` per check; `NOT-OBSERVED` means the undefined behaviour was silent in that run, as BUGS.md notes for some entries | yes: whether silent undefined behaviour shows depends on the chip |
| Bugs listed for the latest releases (BUGS.md) | `<interpreter> triage/<folder>/repro.py` (or `sh triage/<folder>/run.sh` for ggml C repros) | exit 1, last line `REPRODUCED` on the versions BUGS.md lists; exit 0 on fixed versions | some: BUGS.md says which |
| Every false-positive pattern is kept as a regression test (README) | `.venv/bin/python -m pytest -q tests/test_regression_fp.py` | all passed (GPU tests skipped without a GPU) | no |
| The demo finds one CONFIRMED and one DEFINITE out-of-bounds read (README quick start) | `.venv/bin/airlean demo` | `[CONFIRMED] oob-read` and `[DEFINITE] oob-read` lines, exit 1 | no |
| `layer_norm` on MLX 0.32.4 gives a DEFINITE out-of-bounds write (README) | the `airlean check -c ...` line of the README | `[DEFINITE] oob-write in layer_normfloat32`, exit 1; on MLX 0.32.5 `no findings in 11 of 13 launches`, exit 0 | no |
| Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable built from the proofs, with no `sorry` and no axiom beyond Lean's standard three (README) | `.venv/bin/airlean setup --lean && python3 scripts/lean_forbidden.py lean && (cd lean && lake env lean AxiomAudit.lean)`, then `.venv/bin/airlean doctor` | the build succeeds; the scan prints `clean: ...` and exits 0; the audit passes (no axiom beyond `propext`, `Classical.choice`, `Quot.sound`); `doctor` prints `Lean deciders: 12 of 12 built and current` ([lean.md](lean.md), [lean/README.md](../lean/README.md)) | no |
| 442 of 684 fuzz ops are judged only against float64 (non-metamorphic/float-only ops; [findings.md](findings.md#tolerances-of-the-numeric-oracles)) | `.venv/bin/python -c "from airlean.fuzz import ops, metamorphic as M, dtypes as D; r = M.annotate(ops.registry()).values(); two = lambda s: any(x.cls in ('exact', 'intify') or (x.cls == 'int' and any(d in D.INTS or d == 'bool' for d in s.dtypes)) for x in s.metamorphic); print(len(r), sum(not two(s) for s in r))"` | `684 442` | no |
| Overhead of `record` and `check` (README, "Overhead") | `airlean check --keep -- <program>` on the programs of `scripts/ledger.py` | within run-to-run noise of the README table on an idle M4 Pro | yes: times scale with the chip |
| Verdicts on real recordings are unchanged (golden ledger) | `.venv/bin/python scripts/ledger.py` | `no difference from the committed ledger`, exit 0 | yes: stage A results come from this GPU |
