# AIRLean: Lean formalisation

Lean 4 (v4.34.1), Lean core only (no Mathlib). AIRLean's entire CLI, recording reader, AIR
evaluator, Stage A/D host coordination, inter-dispatch hazard analysis, Waves 1–9 checks, report
generation, and verdict deciders live in compiled Lean 4; the proofs in `AIRLean/` show that the
rules they run are sound for the Lean model. What is proved, assumed, and only tested is in
[docs/lean.md](../docs/lean.md).

## Building

```bash
airlean setup --lean                              # lake build in lean/: AIRLean proofs + airlean-bin
airlean doctor                                    # whether airlean-bin (22 subcommands) is built and current
cd lean && lake build airlean-test                # multicall binary for 13 test helpers & native-suite
cd lean && lake exe airlean-test native-suite     # 37 compiled native Lean test suites (~0.2 s CPU)
cd lean && lake env lean AxiomAudit.lean          # axiom audit (2,082 listed theorems, 105,405 constants)
cd lean && lake env lean StatementsAudit.lean     # statement & Cmd TCB audit (77 headline theorems)
```

A plain `lake build` builds `defaultTargets` (`AIRLean` and `airlean-bin`). `airlean/lean/exe.py`
locates `airlean-bin` / `airlean-test` (and generates thin POSIX shims under `lean/.lake/build/bin/`
for each subcommand) and verifies currency via `.airlean` SHA-256 bundle stamps (`bundle_stamp`,
hashing the Lean sources, executable, and `libleanshared.dylib`); a run that needs a missing or
stale binary stops with exit 4. The macOS arm64 wheel (`scripts/build_wheel.py`) carries the
stripped `airlean-bin`, its shims, `libleanshared.dylib`, Lean sources, and `cadical` prebuilt, so
an installed AIRLean needs no Lean toolchain. The pytest session (`tests/conftest.py`) builds both
`airlean-bin` and `airlean-test` before the first test (or reuses prebuilt CI binaries when
`AIRLEAN_PREBUILT_LEAN=1`).

## Multicall binaries & subcommands

`lakefile.toml` defines three Lean libraries (`AIRLean`, `Cmd`, and `CmdTest` compiled with
`moreLeancArgs = ["-O0"]` to cut C compile time ~8× for the native test suites) and two multicall
`[[lean_exe]]` binaries:

- **`airlean-bin`** (`AirleanBin.lean`, `22` subcommands matching `airlean.lean.exe.PROD_SUBCMDS` / `EXES`)
- **`airlean-test`** (`AirleanTest.lean`, `13` test/generator subcommands)

Each subcommand root lives under `lean/Cmd/<Root>.lean`, except `native-suite` which lives in
`lean/CmdTest/NativeSuite.lean` and `lean/CmdTest/NativeSuiteWaves.lean`.

| Subcommand | Binary | Root | Decides or does |
|---|---|---|---|
| `cli` | `airlean-bin` | `Cmd.NativeCli` | Full native `airlean` CLI (`check`, `analyze`, `record`, `kernel`, `prove`, `diff`, `explain`, `report`, `doctor`, `rec`, `perf`, `verify`, etc.) |
| `nativecli` | `airlean-bin` | `Cmd.NativeCli` | Native subcommand dispatch (`report-lint`, `verify-receipt`, `diff`, `metal-info`, `metallib-audit`, `wavecheck`, ...) |
| `verdictcheck` | `airlean-bin` | `Cmd.VerdictCheck` | Tier guards, preview gate, hardware-gate caps, known-bug labels, Stage A/D tiers, float-CAS/sentinel/barrier-uniformity lints, seal verification, patch acceptance, kernel identity, AIR info, CONFIRMED from GPU observations |
| `airlean-check` | `airlean-bin` | `Cmd.AirCheck` | Witness replay of Stage B findings; `airlean verify` |
| `monitorcheck` | `airlean-bin` | `Cmd.MonitorCheck` | Taint monitor tier check for Stage B DEFINITE findings |
| `hazardcheck` | `airlean-bin` | `Cmd.HazardCheck` | Inter-dispatch candidate pairs, Metal 4 ordering/barriers, heap aliasing, unwritten-read and perf-write notes, and tiers |
| `apicheck` | `airlean-bin` | `Cmd.ApiCheck` | Metal API rules (UAF, concurrent encoder use, residency, host lifecycle) |
| `symbcheck` | `airlean-bin` | `Cmd.SymbCheck` | Standalone formula and `--air` CaDiCaL LRAT proof verification in Lean (production Stage C runs inside `leaneval --symb`) |
| `coveragecheck` | `airlean-bin` | `Cmd.CoverageCheck` | Coverage block, `--require-coverage`, data-dependency analysis, and kernel coverage tables |
| `nancheck` | `airlean-bin` | `Cmd.NanCheck` | NaN origin and precision sites |
| `fuzzcheck` | `airlean-bin` | `Cmd.FuzzCheck` | Fuzz value CONFIRMED checks and interval bounds |
| `overflowcheck` | `airlean-bin` | `Cmd.OverflowCheck` | 32-bit index overflow analysis |
| `proveCheck` | `airlean-bin` | `Cmd.ProveCheck` | Formal verification (`airlean prove`) |
| `leaneval` | `airlean-bin` | `Cmd.LeanEval` | Lean AIR evaluator: Stage B, Stage C (`--symb`), Stage D reference run, inter-dispatch access sets, `--layout` inspection, and NaN/precision searches |
| `metallibparse` | `airlean-bin` | `Cmd.MetallibParse` | Pure-Lean Apple `.metallib` (`MTLB`) container parser and bitcode slicer |
| `wavecheck` | `airlean-bin` | `Cmd.WaveCheck` | 57 compiled persistent JSON-RPC ops covering Waves 1–9 generalized Metal audits, gates, and hardware litmus checks |
| `reportcmd` | `airlean-bin` | `Cmd.ReportCmd` | Core report formatting (text, HTML, SARIF, JUnit, Xcode, GitHub), OSV, diagnostics, and assumption diffs |
| `enginecmd` | `airlean-bin` | `Cmd.EngineCmd` | Core engine ops (TOML config parsing, sampling, shard merging, findings fingerprinting/suppression, cache keys, init/mutate) |
| `reccmd` | `airlean-bin` | `Cmd.RecCmd` | Recording validation, info/census, redaction, and stream tracking |
| `hazardextcmd` | `airlean-bin` | `Cmd.HazardExtCmd` | Extended hazard trace extraction, host-race, frame-ring, remanence, and launch-limit checks |
| `explainperfcmd` | `airlean-bin` | `Cmd.ExplainPerfCmd` | Causal slicing (`airlean explain`), advisory patch generation, and performance diffing (`airlean perf`) |
| `utilcmd` | `airlean-bin` | `Cmd.UtilCmd` | Clang ABI parsing, `--auto` harness synthesis, CPU-IR normalization, and CLI formatting utilities |
| `native-suite` | `airlean-test` | `CmdTest.NativeSuite` | Runs all `37` compiled native Lean test suites (`lean/CmdTest/NativeSuite.lean` + `NativeSuiteWaves.lean`); invoked by `tests/test_native_suite.py` |
| `accesscheck` | `airlean-test` | `Cmd.AccessCheck` | Access tables against `AccessSets.Safe` |
| `evaltest` | `airlean-test` | `Cmd.EvalTest` | Single-thread evaluator on hand-built programs |
| `memcheck` | `airlean-test` | `Cmd.MemCheck` | Layout, GEP, and memory encoding tests |
| `recread` | `airlean-test` | `Cmd.RecRead` | Recording reader test driver |
| `intcheck` | `airlean-test` | `Cmd.IntCheck` | Integer operations verification helper |
| `floatcheck` | `airlean-test` | `Cmd.FloatCheck` | Float operations verification helper |
| `grouptest` | `airlean-test` | `Cmd.GroupTest` | Threadgroup scheduler test driver |
| `shadowcheck` | `airlean-test` | `Cmd.ShadowCheck` | Post-dominators, regions, and memory shadows of the taint monitor |
| `symbenum` | `airlean-test` | `Cmd.SymbEnum` | Stage C solver (`Symb/Enum.lean`) test driver |
| `airparse` | `airlean-test` | `Cmd.AirParse` | Lean AIR parser test driver |
| `boundsgen` | `airlean-test` | `Cmd.BoundsGen` | Exports tolerance/overflow bounds from `AIRLean/Bounds/Fuzz.lean` |
| `drtest` | `airlean-test` | `Cmd.Drtest` | Data-race / memory-model test helper for `lean/AIRLean/Model/` |

### Audits

- `AxiomAudit.lean` (`lake env lean AxiomAudit.lean`) fails unless all `2,082` listed theorems exist,
  all `105,405` library constants depend only on `propext`, `Classical.choice`, and `Quot.sound`,
  and no constant carries `unsafe`, `extern`, `implemented_by`, or `csimp` attributes
  ([docs/lean.md](../docs/lean.md#axioms)).
- `StatementsAudit.lean` (`lake env lean StatementsAudit.lean`) audits `77` headline theorems'
  elaborated `Prop` contracts, `57` `Trust.citedTheorems`, `43,371` `TrustedClosure` core theorems,
  `1,786` `Cmd` constants, and the 6 Lean 4 codegen-hook `PersistentEnvExtension`s (set
  `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` to emit `STATEMENT_CONTRACT_JSON`/`STATEMENT_POLICY_JSON`).
- `scripts/lean_forbidden.py lean` scans all `483` `.lean` files and `lakefile.toml` for forbidden
  constructs, and `scripts/arch_lint.py` enforces `0` `partial def` declarations under `lean/AIRLean/`.

## Sources

`lean/` contains `483` `.lean` files total (`442` files across `20` subdirectories under
`lean/AIRLean/`, plus `lean/Cmd/`, `lean/CmdTest/`, and top-level driver/audit files):

| Directory | What |
|---|---|
| `Model/` | Schedule independence of race-free kernels: barrier intervals (`Epoch`, `EpochSeq`, `Phases`, `PhasesLast`), collectives, `Atomics`, `BenignRaces`, `Barriers`, `Grid`, `Simd*`, `Progress`, and weak-memory `Litmus` |
| `Access/` | Access-set race check (`AccessSets`, `AccessGroup`) and dead/no-op write analysis (`PerfWrites`) |
| `Hazard/` | GPU command ordering (`CmdOrder*`), heap aliasing (`HeapAlias`), Metal 4 barriers, trace extraction (`TraceExtract`), frame-ring/remanence, and inter-dispatch rules (`Hazard*`) |
| `Api/` | Metal API rules (`ApiRules`, `ApiRulesCheck`, `ArgBufCheck`, `HostLifecycle`) |
| `Taint/` | Noninterference of the taint monitor (`TaintNI`, `TaintNIFull`) |
| `Bounds/` | Rounding-error, overflow, extent, chain, and fuzzer tolerance bounds (`ErrorBounds`, `FormatBounds`, `KernelBounds`, `KernelExtent`, `Chain`, `Fuzz`) |
| `IR/` | AIR lexer, parser, printer, bitcode/metallib decoders, devirtualisation, CFG, post-dominators, WTO, and CPU-IR normalization |
| `Sem/` | Model of AIR: integers, floats, memory, textures, tensors, the evaluator, the threadgroup scheduler, the taint monitor, the Stage B finder, and their proofs |
| `Check/` | Witness replay (`airlean-check`) |
| `Rec/` | Native recording reader, `.blobs` codecs, inflate/SHA-256, validation, info, redaction, and witness certificates |
| `Verdict/` | Verdict rules, tier guards, seal records, hardware profiles, trust records, opt/litmus gates, and lints (`verdictcheck`) |
| `Coverage/` | Coverage block and support analysis (`coveragecheck`) |
| `Nan/` | NaN-origin and precision rules (`nancheck`) |
| `Symb/` | Bit-vector formulas, CNF encoding, LRAT checking, abstract domains, and symbolic evaluation (`leaneval --symb`, `symbcheck`) |
| `Overflow/` | 32-bit index overflow model, known-bits/demanded guards, and analysis (`overflowcheck`) |
| `Fuzz/` | Exact values, series/interval enclosures, and error bounds of fuzzed operations (`fuzzcheck`) |
| `Prove/` | Prove mode (`proveCheck`), relational equivalence, roundoff/ideal-real bridges, and soundness/termination theorems |
| `Engine/` | Core engine modules: TOML config parsing, grid sampling, shard merging, findings fingerprinting/suppression, cache keys, project init, mutant classification, and CLI formatting |
| `Report/` | Report formatters (text, HTML, SARIF, JUnit, Xcode, GitHub), OSV, diagnostics, causal slicing (`ExplainCore`), advisory patches, performance diffing, and assumption diffs |
| `Native/` | Full native CLI argument parser (`CliArgs`), streaming recording reader (`RecReader`), Metal toolchain orchestration (`MetalToolchain`), ObjC Metal host bridge (`MetalHost`), and pipeline (`Pipeline`) |

Each section of [docs/lean.md](../docs/lean.md) names the files it describes.
