# Upstream test suite recipes

CLI recipes and starter baselines for recording, analysing, and baseline-diffing upstream test
suites of MLX, PyTorch MPS (`test_mps.py`), and llama.cpp (`test-backend-ops`) with
`airlean record`, `airlean analyze`, and `airlean diff`.

> **Note:** The committed files under `examples/upstream-suites/baselines/` are minimal `--no-gpu`
> starter snapshots (not exhaustive baselines for every `-k` / `--ops` filter below). Regenerate a
> baseline for your own filter after verifying a clean run.

## 1. MLX unit tests

```bash
airlean record -o out/mlx.mtlrec -- \
  .venv/bin/python -m pytest /path/to/mlx/python/tests -k test_fft
airlean analyze out/mlx.mtlrec --no-gpu \
  --new-since examples/upstream-suites/baselines/mlx.json \
  --json -o out/mlx.json
```

## 2. PyTorch MPS (`test_mps.py`)

```bash
airlean record -o out/torch-mps.mtlrec -- \
  .venv/bin/python -m pytest /path/to/pytorch/test/test_mps.py -k test_add
airlean analyze out/torch-mps.mtlrec --no-gpu \
  --new-since examples/upstream-suites/baselines/torch-mps.json \
  --json -o out/torch-mps.json
```

## 3. llama.cpp / ggml (`test-backend-ops`)

```bash
airlean record -o out/llama-tbo.mtlrec -- \
  /path/to/llama.cpp/build/bin/test-backend-ops test -b MTL -o GROUP_NORM,UPSCALE
airlean analyze out/llama-tbo.mtlrec --no-gpu \
  --new-since examples/upstream-suites/baselines/llama-tbo.json \
  --json -o out/llama-tbo.json
```

## Updating a baseline and diffing runs

After verifying a clean run on your target release, save the JSON report as your baseline:

```bash
airlean analyze out/mlx.mtlrec --no-gpu --json -o examples/upstream-suites/baselines/mlx.json
```

Compare two saved JSON reports at any time with `airlean diff`:

```bash
airlean diff examples/upstream-suites/baselines/mlx.json out/mlx.json
```
