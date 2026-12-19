# AIRLean: Lean formalisation

Lean 4 (v4.34.1), Lean core only (no Mathlib). Every CONFIRMED and DEFINITE finding comes from
one of the executables below; the proofs in `AIRLean/` show that the rules they run are sound
for the Lean model. What is proved, assumed and only tested is in
[docs/lean.md](../docs/lean.md).

## Building

```bash
airlean setup --lean   # lake build in lean/: the proofs and the 12 production executables
airlean doctor         # whether each production executable is built and current
cd lean && lake build NAME   # one test-only executable or the generator
cd lean && lake env lean AxiomAudit.lean   # the axiom audit (after lake build)
```

A plain `lake build` builds the same set as `airlean setup --lean` (the lakefile's
`defaultTargets`). `airlean/leanexe.py` locates each executable and checks that it is built
from the current sources (`lake build --no-build`); a run that needs one that is missing or stale
stops with exit 4. The macOS arm64 wheel (`scripts/build_wheel.py`) carries the production
executables prebuilt, so an installed AIRLean needs no Lean toolchain. The test suite builds the
production executables once per session (`tests/conftest.py`); a test that needs a test-only
executable builds it itself.

## Executables

The `[[lean_exe]]` targets of `lakefile.toml`; each root is `lean/<Root>.lean`.

| Executable | Root | Kind | Decides or does | Called from |
|---|---|---|---|---|
| `verdictcheck` | `VerdictCheck` | production | tier guards, preview gate, hardware-gate caps, known-bug labels, stage A/D tiers, float-CAS and sentinel lints, kernel identity, AIR info, CONFIRMED from GPU observations | `airlean/verdict.py`, `airlean/observed.py`, `airlean/airinfo.py` |
| `airlean-check` | `AirCheck` | production | witness replay of stage B findings; `airlean verify` | `airlean/verify.py` |
| `monitorcheck` | `MonitorCheck` | production | the taint monitor's tier of stage B DEFINITE findings, for launches whose finder run did not already stand for it (`leanstageb.monitor_covers`) | `airlean/monitorlean.py` |
| `hazardcheck` | `HazardCheck` | production | inter-dispatch candidate pairs, Metal 4 ordering/barriers, heap aliasing, unwritten-read and perf-write notes, and tiers | `airlean/hazard/lean.py` |
| `apicheck` | `ApiCheck` | production | Metal API rules | `airlean/apicheck.py` |
| `symbcheck` | `SymbCheck` | production | standalone formula and `--air` CaDiCaL LRAT proof verification in Lean (production stage C runs inside `leaneval --symb`) | `airlean/symb/lean.py` |
| `coveragecheck` | `CoverageCheck` | production | the coverage block, `--require-coverage`, and kernel coverage tables | `airlean/covcheck.py`, `airlean/coverage.py` |
| `nancheck` | `NanCheck` | production | NaN origin and precision sites | `airlean/nanlean.py` |
| `fuzzcheck` | `FuzzCheck` | production | fuzz value CONFIRMED | `airlean/fuzz/leanfuzz.py` |
| `overflowcheck` | `OverflowCheck` | production | 32-bit index overflow | `airlean/overflow.py` |
| `proveCheck` | `ProveCheck` | production | `airlean prove` | `airlean/prove.py` |
| `leaneval` | `LeanEval` | production | the Lean evaluator: stage B, stage C (`--symb`), stage D's reference run, inter-dispatch access sets, `--layout` inspection, and NaN/precision searches | `airlean/leanstageb.py`, `airlean/symb/lean.py`, `airlean/symb/check.py`, `airlean/hazard/access.py`, `airlean/patch.py`, `airlean/nanlean.py` |
| `accesscheck` | `AccessCheck` | test-only | access tables against `AccessSets.Safe` | `tests/leancheck.py` |
| `evaltest` | `EvalTest` | test-only | the single-thread evaluator on hand-built programs | `tests/lean/test_lean_eval.py` |
| `memcheck` | `MemCheck` | test-only | layout, GEP and memory encoding | `tests/lean/test_lean_mem.py` |
| `recread` | `RecRead` | test-only | the recording reader against `airlean/recording.py` | `tests/lean/test_lean_rec.py` |
| `intcheck` | `IntCheck` | test-only | integer operations against the interpreter | `tests/lean/test_lean_int.py` |
| `floatcheck` | `FloatCheck` | test-only | float operations against the interpreter | `tests/lean/test_lean_float.py` |
| `grouptest` | `GroupTest` | test-only | the threadgroup scheduler | `tests/lean/test_lean_group.py` |
| `shadowcheck` | `ShadowCheck` | test-only | post-dominators, regions and memory shadows of the taint monitor | `tests/lean/test_lean_shadow.py` |
| `symbenum` | `SymbEnum` | test-only | stage C's solver (`Symb/Enum.lean`) on the Python solver's calls | `tests/lean/test_lean_symb_enum.py` |
| `airparse` | `AirParse` | test-only | the Lean AIR parser against the reference parser in `tests/air_ref/` | `tests/lean/test_lean_parse.py` |
| `boundsgen` | `BoundsGen` | generator | prints `airlean/fuzz/bounds_gen.py` from `AIRLean/Bounds/Fuzz.lean` | by hand; `tests/lean/test_lean.py` checks the file is current |

`AxiomAudit.lean` is not an executable: `lake env lean AxiomAudit.lean` fails unless every
listed theorem exists and every constant of the library depends only on `propext`,
`Classical.choice` and `Quot.sound` (docs/lean.md, "Axioms").

## Sources

`AIRLean.lean` imports every module (directly or transitively). In `AIRLean/`:

| Path | What |
|---|---|
| `Epoch`, `EpochSeq`, `Phases`, `PhasesLast`, `Atomics`, `BenignRaces`, `Barriers`, `Grid`, `Simd`, `SimdOrder`, `SimdPhases`, `Progress` | schedule independence of race-free kernels: barrier intervals, collectives, atomics, benign races, barrier progress, threadgroups, SIMD lock-step, spin-waits |
| `AccessSets`, `AccessGroup` | the access-set race check (`accesscheck`) |
| `CmdOrder*`, `Hazard*`, `HeapAlias`, `PerfWrites`, `KernelExtent` | ordering of GPU commands, heap aliasing, performance write notes and the inter-dispatch rules (`hazardcheck`) |
| `ApiRules`, `ApiRulesCheck` | Metal API rules (`apicheck`) |
| `TaintNI`, `TaintNIFull` | noninterference of the taint monitor |
| `ErrorBounds`, `FormatBounds`, `KernelBounds` | rounding-error and overflow bounds behind the fuzzer's tolerances |
| `IR/` | AIR lexer, parser, printer, CFG and post-dominators |
| `Sem/` | the model of AIR: integers, floats, memory, the evaluator, the threadgroup scheduler, the taint monitor, the stage B finder, and their proofs |
| `Check/` | the witness replay (`airlean-check`) |
| `Rec/` | the recording reader and witness certificates |
| `Verdict/` | verdict rules (`verdictcheck`) |
| `Coverage/` | the coverage block (`coveragecheck`) |
| `Nan/` | NaN-origin and precision rules (`nancheck`) |
| `Symb/` | bit-vector formulas, their CNF encoding and symbolic evaluation (`symbcheck`) |
| `Overflow/` | the 32-bit index overflow model and analysis (`overflowcheck`) |
| `Fuzz/`, `Bounds/` | exact values and error bounds of fuzzed operations (`fuzzcheck`, `boundsgen`) |
| `Prove/` | prove mode and its soundness theorem (`proveCheck`) |

Each section of [docs/lean.md](../docs/lean.md) names the files it describes.
