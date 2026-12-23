# Evaluation & hardware probes (`eval/`)

This directory holds AIRLean's evaluation cases, recorded benchmark results, and empirical Apple Silicon GPU probes:

- [`eval/bench/`](bench/): historical bug cases (`hist/*.py`, `hist-cases.tsv`, `hist-notes.tsv`) and
  recorded benchmark results (`results.jsonl`, `hist-results.jsonl`). See
  [docs/benchmark.md](../docs/benchmark.md) for how to run and reproduce the benchmark.
- [`eval/research/`](research/README.md): standalone Metal GPU hardware probes (`probes/*.py`,
  `harness.py`, `run_probes.py`, `results.json`) backing the empirical hardware facts in
  [docs/apple-gpu.md](../docs/apple-gpu.md) and `airlean/hazard/assumptions.py`.
