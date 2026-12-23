# AIRLean: Lean formalisation

Lean 4 (v4.34.1), Lean core only (no Mathlib). Every CONFIRMED and DEFINITE finding comes from
one of the runtime deciders below; the proofs in `AIRLean/` show that the rules they run are sound
for the Lean model. What is proved, assumed and only tested is in
[docs/lean.md](../docs/lean.md).

## Building

```bash
airlean setup --lean                       # lake build in lean/: AIRLean proofs + airlean-bin
airlean doctor                             # whether all 12 runtime deciders are built and current
cd lean && lake build airlean-test         # multicall binary for the 12 test-only helpers & generator
cd lean && lake env lean AxiomAudit.lean   # the axiom audit (after lake build)
```

A plain `lake build` builds `defaultTargets` (`AIRLean` and `airlean-bin`). `airlean/lean/exe.py`
locates `airlean-bin` / `airlean-test` (and generates thin POSIX shims under `lean/.lake/build/bin/`
for each subcommand) and checks that it is built from the current sources (`lake build --no-build`,
or portable `.airlean` SHA-256 stamps in prebuilt wheels);
a run that needs a missing or stale decider stops with exit 4. The macOS arm64 wheel
(`scripts/build_wheel.py`) carries `airlean-bin`, its 12 shims, and `cadical` prebuilt, so an
installed AIRLean needs no Lean toolchain. The test suite builds `airlean-bin` once per session
(`tests/conftest.py`); a test that needs `airlean-test` builds it automatically.

## Multicall binaries & subcommands

`lakefile.toml` builds two multicall `[[lean_exe]]` binaries — `airlean-bin` (`AirleanBin.lean`,
12 runtime subcommands) and `airlean-test` (`AirleanTest.lean`, 12 test/generator subcommands).
Each subcommand root lives under `lean/Cmd/<Root>.lean`.

| Subcommand | Binary | Root (`lean/Cmd/`) | Decides or does | Called from |
|---|---|---|---|---|
| `verdictcheck` | `airlean-bin` | `VerdictCheck` | tier guards, preview gate, hardware-gate caps, known-bug labels, stage A/D tiers, float-CAS, sentinel, and barrier-uniformity lints, seal verification, patch acceptance and fixups, kernel identity, AIR info, CONFIRMED from GPU observations | `airlean/lean/verdict.py`, `airlean/lean/seal.py`, `airlean/lean/observed.py`, `airlean/lean/airinfo.py` |
| `airlean-check` | `airlean-bin` | `AirCheck` | witness replay of stage B findings; `airlean verify` | `airlean/engine/verify.py` |
| `monitorcheck` | `airlean-bin` | `MonitorCheck` | the taint monitor's tier of stage B DEFINITE findings, for launches whose finder run did not already stand for it (`airlean.lean.stageb.monitor_covers`) | `airlean/lean/monitor.py` |
| `hazardcheck` | `airlean-bin` | `HazardCheck` | inter-dispatch candidate pairs, Metal 4 ordering/barriers, heap aliasing, unwritten-read and perf-write notes, and tiers | `airlean/hazard/lean.py` |
| `apicheck` | `airlean-bin` | `ApiCheck` | Metal API rules | `airlean/hazard/apicheck.py` |
| `symbcheck` | `airlean-bin` | `SymbCheck` | standalone formula and `--air` CaDiCaL LRAT proof verification in Lean (production stage C runs inside `leaneval --symb`) | `airlean/symb/lean.py` |
| `coveragecheck` | `airlean-bin` | `CoverageCheck` | the coverage block, `--require-coverage`, data-dependency analysis, and kernel coverage tables | `airlean/lean/covcheck.py`, `airlean/record/reader.py`, `airlean/dev/coverage.py` |
| `nancheck` | `airlean-bin` | `NanCheck` | NaN origin and precision sites | `airlean/lean/nan.py` |
| `fuzzcheck` | `airlean-bin` | `FuzzCheck` | fuzz value CONFIRMED | `airlean/lean/fuzzwire.py`, `airlean/fuzz/leanfuzz.py` |
| `overflowcheck` | `airlean-bin` | `OverflowCheck` | 32-bit index overflow | `airlean/checks/overflow.py` |
| `proveCheck` | `airlean-bin` | `ProveCheck` | `airlean prove` | `airlean/checks/prove.py` |
| `leaneval` | `airlean-bin` | `LeanEval` | the Lean evaluator: stage B, stage C (`--symb`), stage D's reference run, inter-dispatch access sets, `--layout` inspection, and NaN/precision searches | `airlean/lean/stageb.py`, `airlean/symb/lean.py`, `airlean/symb/check.py`, `airlean/hazard/access.py`, `airlean/report/patch.py`, `airlean/lean/nan.py` |
| `accesscheck` | `airlean-test` | `AccessCheck` | access tables against `AccessSets.Safe` | `tests/leancheck.py`, `tests/lean/test_lean_group.py` |
| `evaltest` | `airlean-test` | `EvalTest` | the single-thread evaluator on hand-built programs | `tests/lean/test_lean_eval.py` |
| `memcheck` | `airlean-test` | `MemCheck` | layout, GEP and memory encoding | `tests/lean/test_lean_mem.py` |
| `recread` | `airlean-test` | `RecRead` | the recording reader against `airlean/record/reader.py` | `tests/lean/test_lean_rec.py` |
| `intcheck` | `airlean-test` | `IntCheck` | integer operations against the interpreter | `tests/lean/test_lean_int.py` |
| `floatcheck` | `airlean-test` | `FloatCheck` | float operations against the interpreter | `tests/lean/test_lean_float.py` |
| `grouptest` | `airlean-test` | `GroupTest` | the threadgroup scheduler | `tests/lean/test_lean_group.py` |
| `shadowcheck` | `airlean-test` | `ShadowCheck` | post-dominators, regions and memory shadows of the taint monitor | `tests/lean/test_lean_shadow.py` |
| `symbenum` | `airlean-test` | `SymbEnum` | stage C's solver (`Symb/Enum.lean`) on the Python solver's calls | `tests/lean/test_lean_symb_enum.py`, `tests/symb/test_stage_c_enum_divfact_sizes.py` |
| `airparse` | `airlean-test` | `AirParse` | the Lean AIR parser against the reference parser in `tests/air_ref/` and `llvmlite` (LLVM 14) | `tests/lean/test_lean_parse.py`, `tests/lean/test_lean_kernel.py`, `tests/lean/test_parse_crosscheck_lean.py`, `tests/core/test_pr10_parser_drt_fuseddag.py`, `scripts/parse_crosscheck.py` |
| `boundsgen` | `airlean-test` | `BoundsGen` | prints `airlean/fuzz/bounds_gen.py` from `AIRLean/Bounds/Fuzz.lean` | `lake exe airlean-test boundsgen`; checked by `tests/lean/test_lean.py` |
| `drtest` | `airlean-test` | `Drtest` | data-race / memory-model test helper for `lean/AIRLean/Model/` | `tests/core/test_pr10_parser_drt_fuseddag.py` |

`AxiomAudit.lean` is not an executable: `lake env lean AxiomAudit.lean` fails unless every
listed theorem exists (`1,043` listed theorems), every constant of the library depends only on
`propext`, `Classical.choice` and `Quot.sound`, and no constant carries `unsafe`, `extern`,
`implemented_by`, or `csimp` attributes ([docs/lean.md](../docs/lean.md#axioms)). Separately,
`scripts/arch_lint.py` enforces `0` `partial def` declarations under `lean/AIRLean/`
(`MAX_PARTIAL_DEFS = 0`).

## Sources

`AIRLean.lean` imports every module (268 files across 17 subdirectories under `AIRLean/`):

| Directory | What |
|---|---|
| `Model/` | schedule independence of race-free kernels: barrier intervals (`Epoch`, `EpochSeq`, `Phases`, `PhasesLast`), collectives, `Atomics`, `BenignRaces`, `Barriers`, `Grid`, `Simd*`, `Progress` |
| `Access/` | access-set race check (`AccessSets`, `AccessGroup`) and dead/no-op write analysis (`PerfWrites`) |
| `Hazard/` | GPU command ordering (`CmdOrder*`), heap aliasing (`HeapAlias`), Metal 4 barriers, and inter-dispatch rules (`Hazard*`) |
| `Api/` | Metal API rules (`ApiRules`, `ApiRulesCheck`) |
| `Taint/` | noninterference of the taint monitor (`TaintNI`, `TaintNIFull`) |
| `Bounds/` | rounding-error, overflow, extent, and fuzzer tolerance bounds (`ErrorBounds`, `FormatBounds`, `KernelBounds`, `KernelExtent`, `Fuzz`) |
| `IR/` | AIR lexer, parser, printer, devirtualisation, CFG and post-dominators |
| `Sem/` | the model of AIR: integers, floats, memory, textures, tensors, the evaluator, the threadgroup scheduler, the taint monitor, the stage B finder, and their proofs |
| `Check/` | the witness replay (`airlean-check`) |
| `Rec/` | the recording reader, inflate/SHA-256, and witness certificates |
| `Verdict/` | verdict rules, tier guards, seal records, and lints (`verdictcheck`) |
| `Coverage/` | the coverage block (`coveragecheck`) |
| `Nan/` | NaN-origin and precision rules (`nancheck`) |
| `Symb/` | bit-vector formulas, their CNF encoding, LRAT checking, and symbolic evaluation (`leaneval --symb`, `symbcheck`) |
| `Overflow/` | the 32-bit index overflow model and analysis (`overflowcheck`) |
| `Fuzz/` | exact values and error bounds of fuzzed operations (`fuzzcheck`) |
| `Prove/` | prove mode and its soundness theorem (`proveCheck`) |

Each section of [docs/lean.md](../docs/lean.md) names the files it describes.
