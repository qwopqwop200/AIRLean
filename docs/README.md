# Documentation

Start with the [README quick start](../README.md#quick-start), then [usage.md](usage.md).

## Guides & reference

- **[usage.md](usage.md)** — CLI commands, walkthroughs, Python SDK (`airlean.check`, `airlean.capture`, `airlean.client`, `pytest --airlean`), composite GitHub Action (`action.yml`), custom Metal/MLX/PyTorch/llama.cpp/native recipes, Xcode Issue Navigator (`--format xcode`), exit codes, and environment variables.
- **[architecture.md](architecture.md)** — Lean-native pipeline design (`airlean-bin` 22 subcommands, `AIRLean/Native/`, `Cmd/`, `CmdTest/` 37 suites, `lean/ffi/metal_host.m`, flat 12-file Python boundary), on-disk recording format v2 (`.blobs` codecs 0–5), and trust base.
- **[analyses.md](analyses.md)** — Symbolic all-threads stage (`--symbolic`), specification proving (`airlean prove`), Wave 1–9 formal/static analyses, finding tiers, Zero-FP rules, and bug confirmation workflow.
- **[lean.md](lean.md)** — Lean 4 formal proofs (`483` `.lean` files, `2,082` `AxiomAudit.lean` theorems, `77` headline theorems in `StatementsAudit.lean`, standard 3 axioms only, `0` `partial def`s under `lean/AIRLean/`).
- **[apple-gpu.md](apple-gpu.md)** — Measured Apple Silicon GPU semantics and re-detection / held-out / planted-defect benchmarks.
- **[compat.md](compat.md)** — Tested Apple Silicon hardware profiles (`airlean/profiles/*.json`, 8 profiles), macOS/Python compatibility, and stability guarantees.
- **[developer.md](developer.md)** — Local build/test commands, CI workflows, Lean differential testing, and release checklist.

## Schemas & ledgers

- `docs/schema/*.json` — JSON schemas (`findings-v1`, `doctor-v1`, `explain-v1`, `diagnostics-v1`, `diff-v1`, `osv-v1`, `stream-v1`, `recording-v2`, `hw-profile-v1`, `kernel-spec-v1`, `prove-v1`).
- [GitHub Releases](https://github.com/qwopqwop200/AIRLean/releases), [BUGS.md](../BUGS.md), [scripts/README.md](../scripts/README.md), [examples/README.md](../examples/README.md), [tests/README.md](../tests/README.md).
