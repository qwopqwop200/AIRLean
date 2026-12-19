# Documentation

Start with the [README's quick start](../README.md#quick-start), then [usage.md](usage.md).

## Getting started & usage

- [Quick start](../README.md#quick-start): prerequisites, installation, and your first check
- [usage.md](usage.md): `airlean check` and the other commands, reading the output, CI,
  configuration, walkthrough, FAQ, troubleshooting, environment variables, and `out/`
- [custom-kernels.md](custom-kernels.md): checking `mx.fast.metal_kernel`, `torch.mps.compile_shader`,
  standalone `.metal`/`.metallib` files (`airlean kernel`), framework recipes (MLX, PyTorch MPS,
  llama.cpp), and native project recipes (`swift test`, `xcodebuild`, `cargo test`, CMake/`ctest`)
- [api.md](api.md): the Python API (`airlean.check`, `airlean.capture`), the pytest plugin,
  and the recorder's C functions
- [prove.md](prove.md): prove a kernel against a specification for all inputs (`airlean prove`)
- [findings.md](findings.md): the tiers, the false-positive rules, and what to do with a finding
- [compat.md](compat.md): tested chips, macOS, Python, and libraries; what stays stable

## Contracts & formats

- [exit-codes.md](exit-codes.md): exit statuses and their precedence
- [recording-format.md](recording-format.md): on-disk recording format specification
- [schema/findings-v1.json](schema/findings-v1.json): JSON schema for `--json` findings
- [schema/doctor-v1.json](schema/doctor-v1.json): JSON schema for `airlean doctor --json`
- [schema/explain-v1.json](schema/explain-v1.json): JSON schema for `airlean explain --json`
- [schema/diagnostics-v1.json](schema/diagnostics-v1.json): JSON schema for `airlean diagnose --json`
- [schema/diff-v1.json](schema/diff-v1.json): JSON schema for `airlean diff --json`
- [schema/osv-v1.json](schema/osv-v1.json): JSON schema for `airlean osv export` / `osv check --json`
- [schema/stream-v1.json](schema/stream-v1.json): JSON schema for `airlean stream --json`
- [schema/recording-v2.json](schema/recording-v2.json): JSON schema for format 2.x recording lines

## Architecture & formal verification

- [architecture.md](architecture.md): design, pipeline stages, file map, and trust base
- [lean.md](lean.md): what the Lean 4 proofs guarantee, theorem tables, trust base, and axioms
- [symbolic.md](symbolic.md): the symbolic all-threads stage (`--symbolic`)
- [overflow.md](overflow.md): the static 32-bit address-overflow audit
- [apple-gpu.md](apple-gpu.md): measured Apple GPU behaviour that the finding rules rely on

## Results & contributor reference

- [BUGS.md](../BUGS.md): public bug ledger and false-positive regression registry
- [benchmark.md](benchmark.md): re-detection, held-out, and planted-defect benchmarks, validation,
  reproduction levels, and library kernel coverage (`bench/` holds committed benchmark data)
- [developer.md](developer.md): developer commands, test markers, snapshots, hunt tools, and
  releasing checklist
- [leandiff.md](leandiff.md): differential tests of the Lean evaluator
- [scripts/README.md](../scripts/README.md): CI/release gates, verification scripts, and local
  scheduled runs
