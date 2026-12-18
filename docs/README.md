# Documentation

Start with the [README's quick start](../README.md#quick-start), then [usage.md](usage.md).

## Getting started & usage

- [Quick start](../README.md#quick-start): prerequisites, installation, and your first check
- [usage.md](usage.md): `airlean check` and the other commands, reading the output, CI,
  configuration, troubleshooting, environment variables, and the `out/` directory
- [custom-kernels.md](custom-kernels.md): check a kernel written with `mx.fast.metal_kernel`
  or `torch.mps.compile_shader`, or a single kernel in a `.metal` file (`airlean kernel`)
- [native-projects.md](native-projects.md): recipes for `swift test`, `xcodebuild test`,
  `cargo test`, CMake/`ctest`, and `.metallib` build phases
- [tutorial-finding-to-report.md](tutorial-finding-to-report.md): end-to-end walkthrough from
  `airlean check` to triage, `verify`, `export`, `diff`, and an upstream bug report
- [faq.md](faq.md): common questions on exit codes, tiers, SIP/`--resign-copy`, CI runners,
  redaction, and offline operation
- Target cookbooks: [MLX](cookbook/mlx.md), [PyTorch MPS](cookbook/pytorch-mps.md),
  [llama.cpp / ggml](cookbook/llamacpp.md), [custom Metal shaders](cookbook/custom-metal.md)
- [api.md](api.md): the Python API (`airlean.check`, `airlean.capture`), the pytest plugin,
  and the recorder's C functions
- [prove.md](prove.md): prove a kernel against a specification for all inputs (`airlean prove`)
- [findings.md](findings.md): the tiers, the false-positive rules, and what to do with a finding
- [compat.md](compat.md): tested chips, macOS, Python, and libraries; what stays stable

## Contracts & formats

- [exit-codes.md](exit-codes.md): exit statuses and their precedence
- [recording-format.md](recording-format.md): on-disk recording format specification
- [schema/findings-v1.json](schema/findings-v1.json): JSON schema for the `--json` findings
  document
- [schema/doctor-v1.json](schema/doctor-v1.json): JSON schema for `airlean doctor --json`
- [schema/explain-v1.json](schema/explain-v1.json): JSON schema for `airlean explain --json`
- [schema/diagnostics-v1.json](schema/diagnostics-v1.json): JSON schema for `airlean diagnose --json`
- [schema/diff-v1.json](schema/diff-v1.json): JSON schema for `airlean diff --json`
- [schema/osv-v1.json](schema/osv-v1.json): JSON schema for `airlean osv export` / `osv check --json`
- [schema/stream-v1.json](schema/stream-v1.json): JSON schema for `airlean stream --json`
- [schema/recording-v2.json](schema/recording-v2.json): JSON schema for format 2.x recording lines

## Architecture & formal verification

- [architecture.md](architecture.md): design, pipeline stages, file map, and trust base
- [lean.md](lean.md): what the Lean 4 proofs guarantee and what they assume
- [symbolic.md](symbolic.md): the symbolic all-threads stage (`--symbolic`)
- [overflow.md](overflow.md): the static 32-bit address-overflow audit
- [apple-gpu.md](apple-gpu.md): measured Apple GPU behaviour that the finding rules rely on

## Results & reproducibility

- [BUGS.md](../BUGS.md): public bug ledger and false-positive regression registry
- [reproduce.md](reproduce.md): how to verify the claims, in three levels
- [benchmark.md](benchmark.md): the re-detection, held-out, and false-positive benchmarks
- [validation.md](validation.md): how AIRLean's own results are checked: proof hygiene, the Lean
  re-check of known findings, verdict snapshots, the test suite, and the false-positive policy
- [bench/](bench/): historical and regression benchmark case tables and committed results

## Contributor & maintainer reference

- [developer.md](developer.md): developer commands, test markers, snapshot updates, and hunt tools
- [leandiff.md](leandiff.md): differential tests of the Lean evaluator
- [coverage.md](coverage.md): which shipped kernels AIRLean has recorded and analysed
- [scheduled.md](scheduled.md): unattended scheduled checks via launchd
- [self-hosted-runner.md](self-hosted-runner.md): self-hosted Apple Silicon GPU-gate runner setup and fork PR security policy
- [assets/](assets/): README banner SVG and font attribution
