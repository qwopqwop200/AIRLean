# Upstream test suite recipes

One-command recipes for recording, analysing, and baseline-diffing the upstream test suites
of MLX, PyTorch MPS (`test_mps.py`), and llama.cpp (`test-backend-ops`) via
[scripts/upstream_suite.py](../../scripts/upstream_suite.py).

> **Note:** The committed files under `examples/upstream-suites/baselines/` are minimal `--no-gpu`
> starter snapshots (not exhaustive baselines for every `-k` / `--ops` filter below). Regenerate a
> baseline for your own filter with `--update-baseline` after verifying a clean run.

## 1. MLX unit tests

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite mlx \
  --test-path /path/to/mlx/python/tests \
  -k test_fft \
  --baseline examples/upstream-suites/baselines/mlx.json
```

## 2. PyTorch MPS (`test_mps.py`)

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite torch-mps \
  --test-path /path/to/pytorch/test/test_mps.py \
  -k test_add \
  --baseline examples/upstream-suites/baselines/torch-mps.json
```

## 3. llama.cpp / ggml (`test-backend-ops`)

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite llama-tbo \
  --bin /path/to/llama.cpp/build/bin \
  --ops GROUP_NORM,UPSCALE \
  --baseline examples/upstream-suites/baselines/llama-tbo.json
```

## Updating a baseline

Pass `--update-baseline PATH.json` **only after verifying a clean run** on your target release
(`scripts/upstream_suite.py` overwrites `PATH.json` on exit `0` or exit `1`, skipping only on exit
`2`/`3`/`4`). Future runs using that file (via `--baseline PATH.json`, or by updating the default
`examples/upstream-suites/baselines/<suite>.json`) pass `--new-since` and run `airlean diff`
automatically.
