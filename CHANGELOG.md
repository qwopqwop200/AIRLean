# Changelog

All notable changes to AIRLean are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and AIRLean adheres to
Semantic Versioning ([compatibility & stability policy](docs/compat.md#stability)).

## [Unreleased]

### Added

- **Full Lean-native CLI & analysis pipeline**: migrated CLI argument parsing, recording reading,
  AIR compilation/disassembly orchestration, Stage B/C evaluation, Stage A/D Metal host
  coordination, inter-dispatch hazard analysis, Wave 1–9 checks, report generation, caching, and
  verdicts into compiled Lean 4 (`lean/AIRLean/Native/{CliArgs,RecReader,MetalHost,MetalToolchain,Pipeline}.lean`,
  `lean/Cmd/{NativeCli,NativeChecks}.lean`, 6 Core Engine subcommands `reportcmd`/`enginecmd`/`reccmd`/`hazardextcmd`/`explainperfcmd`/`utilcmd`,
  and standalone ObjC Metal host `lean/ffi/metal_host.m` strictly outside Lean's TCB). Added native
  CLI subcommands `lint-report`, `verify-receipt`, `metal-info`, and `wavecheck`, plus
  `--strict-complete` and `--compare-assumptions` flags.
- **Expanded multicall binaries, native test suites, and proof audits**:
  - `airlean-bin` now dispatches `22` compiled subcommands (`EXES = PROD_SUBCMDS`; ~31.3 MB stripped
    in the macOS arm64 wheel).
  - `airlean-test` dispatches `13` subcommands including `native-suite` (`37` compiled native Lean
    test suites in `lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`, built
    as a separate `CmdTest` library with `-O0`).
  - Across `483` `.lean` files (`442` under `lean/AIRLean/`), `lean/AxiomAudit.lean` audits `2,082`
    listed theorems (`105,405` library constants) against only `propext`, `Classical.choice`, and
    `Quot.sound`, and `lean/StatementsAudit.lean` audits `77` headline theorems (`57`
    `Trust.citedTheorems`, `43,371` core theorems, `1,786` `Cmd` constants; `STATEMENT_CONTRACT_JSON`
    gated behind `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1`).
- **Recording `.blobs` format 2 codecs `4` and `5`**: added codec `4` (`shuffle2+zlib` for
  FP16/BF16, default level `6`) and codec `5` (`uniform-fill`, 1-byte constant chunks) alongside
  codecs `0`–`3` (`raw`, `zlib`, `shuffle4+zlib`, `lz4`), selectable via
  `MTLREC_BLOB_CODEC=auto|zlib|shuffle4-zlib|shuffle2-zlib|lz4`.

### Changed

- **Minimal Python SDK boundary with zero third-party runtime dependencies**: reduced `airlean/` to
  24 `.py` files (~3.3k lines, `pyproject.toml` `dependencies = []`, zero PyObjC/numpy runtime
  deps) covering the frozen CLI launcher, `airlean.check()`/`capture()` SDK, `pytest --airlean`
  plugin, and `interpose.m` / `pyhook/` recorder; replaced the legacy Python test hierarchy with
  8 focused root pytest files (~587 lines, 28 fast tests, including `tests/test_contracts.py` and
  `tests/test_regression_bugs.py`).
- **Stripped `airlean-bin` wheel binary**: stripped symbols from the bundled `airlean-bin` (~31.3 MB)
  in `scripts/build_wheel.py`.

### Removed

- Removed `airlean mcp` and `airlean dev` CLI subcommands.
- Removed the legacy Python engine, checker, symbolic, hazard, GPU, fuzzer, target, dev, and
  packaging modules/directories (`airlean/engine/`, `airlean/checks/`, `airlean/symb/`,
  `airlean/hazard/`, `airlean/gpu/`, `airlean/fuzz/`, `airlean/targets/`, `airlean/dev/`,
  `airlean/hw/registry.py`, `airlean/lean/monitor.py`, `eval/`, `skills/airlean/SKILL.md`,
  `packaging/homebrew/airlean.rb`, `scripts/update_homebrew_formula.py`, and `editors/vscode/`),
  superseded by the compiled Lean 4 engine in `lean/AIRLean/` and `lean/Cmd/`.

## [1.2.1]

### Fixed

- **Fail-closed runtime NAX layout gating on unverified NAX GPUs (Zero-FP)**: wired
  `is_nax_coop_tensor_layout_verified` and `is_nax_conv2d_layout_verified` from
  `airlean/hw/registry.py` through `airlean/engine/runopts.py`, `airlean/lean/monitor.py`, and
  `airlean/engine/verify.py` (`certificate()`) into Lean (`Sem/Tensor.lean`, `Sem/Finder.lean`,
  `Sem/EvalDriver.lean`, `Check/Machine.lean`, `Check/Replay.lean`, `Cmd/AirCheck.lean`). Lean
  defaults both flags to `false`, so unverified NAX profiles (such as Apple M6 `26B123` before a
  full NAX tensor dump) route directly to `.unmeasuredNax` (`APPROX`, capped at `SUSPECT`) while
  verified M5 Pro (`26C62` / `26C91`) profiles keep `DEFINITE` verdicts.
- **GitHub Release publishing in `.github/workflows/release.yml`**: passed
  `--repo "$GITHUB_REPOSITORY"` to `gh release create` so the `github-release` job (which runs
  without `actions/checkout`) publishes GitHub Releases automatically after PyPI, provenance, and
  CycloneDX SBOM attestations succeed.
- **Documentation audit-count sync**: aligned `README.md`, `docs/README.md`, `docs/lean.md`,
  `lean/README.md`, `llms.txt`, and `skills/airlean/SKILL.md` with the live `AxiomAudit.lean`
  counts (`1,043` listed theorems and `63,193` library constants).

## [1.2.0]

### Added

- **Expanded mechanized Lean 4 proofs** — `lean/AxiomAudit.lean` now audits `1,043` listed theorems
  (up from `918`) and `63,177` library constants across `296` `.lean` files (~213k lines) using
  only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - Stage C symbolic query soundness (`lean/AIRLean/Symb/TabSound.lean`)
  - Monitor and Stage B finder bridge proofs (`lean/AIRLean/Sem/FinderBridgeSound.lean`)
  - Scheduler-to-model bridges (`lean/AIRLean/Sem/GroupModelBridge.lean`)
  - Prove-mode termination and auxiliary soundness proofs (`lean/AIRLean/Prove/SoundExtra.lean`)
  - AIR lexer, canonical parser/printer, and module well-formedness proofs (`lean/AIRLean/IR/ParseProof.lean`)
  - Recording reader path/bounds and decider certificate invariants (`lean/AIRLean/Rec/ReaderProof.lean`)
- **`airlean-check --rcp` and expanded `SpecUlp.lean` bounds**: GPU-measured fast-fp32 reciprocal
  table promotion in Lean witness replay (`airlean-check --rcp`), plus safe-domain ULP interval
  bounds in `lean/AIRLean/Sem/SpecUlp.lean` for precise `asinh`, `acosh`, `atanh`, `sinpi`,
  `cospi`, and `tanpi` (and their `half` variants).
- **Apple M5 (`Apple10`) NAX 16×16 tensor layouts, hardware profile `26C91`, and portable NAX probe**:
  - Added measured NAX 16×16 `cooperative_tensor` (`matmul2d`, `op = 0, 1, 2`, all 13/13 dtypes +
    Metal 4.1 FP8/FP4 destinations) and `convolution2d` (all 9/9 dtypes) layouts in
    `lean/AIRLean/Sem/Tensor.lean`, with injectivity proofs in `lean/AIRLean/Sem/TensorProof.lean`
    (`fragNax_injective`, `fragNax_bounds`, `coopCoordNax_injective`) and live 44/44 GPU-vs-Lean
    verification on Apple M5 Pro (`26C91`).
  - Added full 9/9 hardware profile `airlean/hw/profiles/apple-m5-pro-macos-27.3-26c91.json` and
    enabled `nax_coop_tensor_layout_verified` / `nax_conv2d_layout_verified` on M5 Pro profiles
    (M6 and unprofiled builds remain fail-closed `false`).
  - Added `eval/research/probes/tensor.py --nax` portable probe for Apple10/Apple11 NAX silicon.
- **Developer experience, MCP server, and packaging**:
  - Automatic `.py` interpreter wrapping for `airlean check`, `airlean record`, and
    `airlean nan-origin` (`airlean check script.py` uses the active non-SIP Python interpreter).
  - `airlean init [--ci] [--force] [--dir DIR]` project scaffolding for `.airlean.toml` and
    optional `.github/workflows/airlean.yml`.
  - `airlean kernel --watch [--watch-interval SEC] [--watch-include PATH]` live re-checking when
    a `.metal` shader, local `#include` header, or `--spec` changes.
  - `airlean mcp` read-only stdio JSON-RPC 2.0 MCP server exposing `doctor`, `kernel`, `analyze`,
    `explain`, and `verify`.
  - VS Code / Cursor `.vsix` packaging workflow (`cd editors/vscode && npm run package`) and
    Homebrew formula template (`packaging/homebrew/airlean.rb`, stamped at release time by
    `scripts/update_homebrew_formula.py`).

### Changed

- **Zero `partial def` declarations under `lean/AIRLean/`**: eliminated all `121` `partial def`s
  and locked the ratchet at `MAX_PARTIAL_DEFS = 0` in `scripts/arch_lint.py`.
- **10.7× Lean 4 proof build speedup** across the top 4 proof modules (`Prove/RunSem.lean`,
  `Prove/SimdSem.lean`, `Prove/RunSemAux.lean`, `Sem/FinderSound.lean`).
- **CI and documentation improvements**: faster CI paths, a 2-minute walkthrough in
  [docs/usage.md](docs/usage.md#2-minute-walkthrough), synchronized Lean metrics, and community
  contribution instructions for Apple Silicon hardware profiles and NAX layouts in
  [docs/compat.md](docs/compat.md#contributing-hardware-profiles-and-nax-layouts).

### Fixed

- Deterministic CycloneDX SBOM `serialNumber` generation in `scripts/generate_sbom.py` and
  `actions/attest` compatibility in the release workflow.

## [1.1.0]

### Added

- **Metal 4 tensor ops & synchronization checking**: graduated Metal 4 `matmul2d`, `convolution2d`,
  tensor slices, and element pointers (`tensor-op`) out of `--preview`, and added Lean fence /
  ordered-atomic race checking (`Check/SyncRace.lean`).
- **IDE, CI, and performance workflows**: in-repo composite GitHub Action (`action.yml`,
  [docs/ci.md](docs/ci.md)), Xcode Issue Navigator diagnostics (`--format xcode`,
  [docs/xcode.md](docs/xcode.md)), VS Code / Cursor extension
  (`editors/vscode/README.md`, later removed), `perf-occupancy` and `perf-simd-util`
  performance facts, and occupancy/SIMD delta tracking in `perf.diff()`.
- **Hardware profile sync hardening**: hardened `scripts/sync_hw_profiles.py` validation and sync
  checks.

## [1.0.0]

### Added

- **Initial stable 1.x release** of AIRLean: `DYLD_INSERT_LIBRARIES` Metal recorder (`interpose.m`)
  paired with Stage A real GPU replay (shader validation + repeat nondeterminism), Stage B Lean 4
  compiled-AIR evaluator (`leaneval` + `airlean-check` + `monitorcheck`), Stage C symbolic
  all-threads checking (`--symbolic`), Stage D differential execution (`--diffexec`),
  inter-dispatch hazard and Metal API checking, and standalone specification proving
  (`airlean prove`).
- **Declarative Apple Silicon hardware profiles** under `airlean/hw/profiles/*.json`, synced into
  `lean/AIRLean/Verdict/HwProfiles.lean` and [docs/compat.md](docs/compat.md) via
  `scripts/sync_hw_profiles.py`, covering full (9/9 rules) profiles + math tables on Apple M4 Pro,
  Apple M5 Pro, and Apple M6 and partial (7/9 rules) profiles + `AIRLMT02` math tables on Apple M1
  and Apple M2.
- **Operational, reporting, and recording CLI commands**: `airlean diagnose`, `airlean osv`,
  `airlean stream`, `airlean merge` / `--shard K/N`, `airlean rec rotate|pack|unpack`,
  `--resign-copy` for hardened-runtime binaries and `.app` bundles, and `airlean perf` /
  `airlean perf diff`.
- **Prebuilt macOS arm64 wheel** (`macosx_15_0_arm64`) bundling `airlean-bin` (12 Lean 4 runtime
  subcommands) and CaDiCaL with SHA-256 source/binary verification, requiring no `elan` installation.
- **Frozen 1.x contracts** enforced by `tests/cli/test_contracts.py`: CLI commands/flags, exit
  codes `0`–`4`, `findings-v1` and auxiliary JSON schemas, recording format `2.x` readability,
  Python API (`airlean.check`, `airlean.capture`), `pytest --airlean`, and public `mtlrec_*` C
  exports.

[Unreleased]: https://github.com/qwopqwop200/AIRLean/compare/v1.2.1...HEAD
[1.2.1]: https://github.com/qwopqwop200/AIRLean/compare/v1.2.0...v1.2.1
[1.2.0]: https://github.com/qwopqwop200/AIRLean/compare/v1.1.0...v1.2.0
[1.1.0]: https://github.com/qwopqwop200/AIRLean/compare/v1.0.0...v1.1.0
[1.0.0]: https://github.com/qwopqwop200/AIRLean/releases/tag/v1.0.0
