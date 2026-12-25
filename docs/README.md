# Documentation

Start with the [README's quick start](../README.md#quick-start), then [usage.md](usage.md).

## Getting started & usage

- [Quick start](../README.md#quick-start): prerequisites, installation (PyPI wheel, source checkout), and your first check
- [usage.md](usage.md): [2-minute walkthrough](usage.md#2-minute-walkthrough), `airlean check` (with automatic `.py` wrapping and `--target-profile`), `airlean init`, `airlean verify-opt`, `metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`, and the other commands, reading the output, CI,
  configuration, [finding-to-bug-report walkthrough](usage.md#walkthrough-finding-to-bug-report), FAQ, troubleshooting, environment variables, and `out/`
- [custom-kernels.md](custom-kernels.md): checking `mx.fast.metal_kernel`, `torch.mps.compile_shader`,
  standalone `.metal`/`.metallib` files (`airlean kernel`, including `--watch`), framework recipes (MLX, PyTorch MPS,
  llama.cpp), and native project recipes (`swift test`, `xcodebuild`, `cargo test`, CMake/`ctest`)
- [api.md](api.md): the Python API (`airlean.check`, `airlean.capture`, `airlean.client`), the pytest plugin,
  and the recorder's C functions
- [ci.md](ci.md): composite GitHub Action (`action.yml`), SARIF code scanning upload, and CI recipes
- [xcode.md](xcode.md): Xcode Issue Navigator diagnostics (`--format xcode`), `xcodebuild`/`swift test`, and build-phase recipes
- [findings.md](findings.md): the tiers, the false-positive rules, and what to do with a finding
- [compat.md](compat.md): tested chips, macOS, Python, and libraries; contributing M3/M5/M6 hardware profiles and NAX layouts; what stays stable

## Contracts & formats

- [usage.md#exit-codes](usage.md#exit-codes): exit statuses and their precedence
- [recording-format.md](recording-format.md): on-disk recording format specification
- [schema/findings-v1.json](schema/findings-v1.json): JSON schema for `--json` findings
- [schema/doctor-v1.json](schema/doctor-v1.json): JSON schema for `airlean doctor --json`
- [schema/explain-v1.json](schema/explain-v1.json): JSON schema for `airlean explain --json`
- [schema/diagnostics-v1.json](schema/diagnostics-v1.json): JSON schema for `airlean diagnose --json`
- [schema/diff-v1.json](schema/diff-v1.json): JSON schema for `airlean diff --json`
- [schema/osv-v1.json](schema/osv-v1.json): JSON schema for `airlean osv export` / `osv check --json`
- [schema/stream-v1.json](schema/stream-v1.json): JSON schema for `airlean stream --json`
- [schema/recording-v2.json](schema/recording-v2.json): JSON schema for format 2.x recording lines
- [schema/hw-profile-v1.json](schema/hw-profile-v1.json): JSON schema for declarative hardware profiles (`airlean/hw/profiles/*.json`)

## Architecture & formal verification

- [architecture.md](architecture.md): design, pipeline stages, compiled `airlean-bin` (`cli` / `AIRLean/Native/`, `wavecheck`, `nativecli`) & `metal_host.m` boundary, 24-file Python SDK boundary, 37 `CmdTest` native suites, module map, and trust base
- [lean.md](lean.md): what the Lean 4 proofs establish (`483` `.lean` files total — `442` under `lean/AIRLean/`, `2,082` listed theorems and `105,405` library constants audited by `AxiomAudit.lean` with standard 3 axioms only, `77` headline theorems / `57` `Trust.citedTheorems` / `43,371` core theorems / `1,786` `Cmd` constants audited by `StatementsAudit.lean`, `0` `partial def` declarations under `lean/AIRLean/`, `*Defs` build-speed separation), theorem tables, trust base, and axioms
- [analyses.md](analyses.md): symbolic all-threads stage (`--symbolic`), specification proving (`airlean prove`), 32-bit address-overflow audit, and Wave 1–9 formal/static analyses (`metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`)
- [apple-gpu.md](apple-gpu.md): measured Apple GPU behaviour that the finding rules rely on

## Results & contributor reference

- [CHANGELOG.md](../CHANGELOG.md): release history and unreleased changes
- [BUGS.md](../BUGS.md): public bug ledger, false-positive cases, and soundness fixes
- [benchmark.md](benchmark.md): re-detection, held-out, and planted-defect benchmarks, validation,
  reproduction levels, snapshot format, and library kernel coverage
- [developer.md](developer.md): developer commands, test markers, hunt tools,
  Lean differential tests, and releasing checklist
- [scripts/README.md](../scripts/README.md): CI/release gates, verification scripts, and local
  scheduled runs
