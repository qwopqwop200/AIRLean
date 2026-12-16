# Changelog

Notable changes per release. "Changes to findings" lists every change that moves a verdict of a
committed snapshot (`tests/golden/`, the GPU gate in `tests/golden/gpu/`, the ledger): a tier, a
finding, a not-analysed reason or the exact-input flag. One line per change: the case, what moved,
and why ([CONTRIBUTING.md](CONTRIBUTING.md)).

## 0.1.0b1

First public release, a beta. It contains:

- `airlean check` / `record` / `analyze`: runs a program unchanged, records every Metal compute
  dispatch with its data, and replays each launch on the GPU under the shader validation layer
  (out-of-bounds accesses, races whose results vary) and in a Lean 4 evaluator of the compiled
  AIR (thread-local out-of-bounds accesses, missing barriers, uninitialised reads, integer
  overflow, barrier divergence) ([docs/usage.md](docs/usage.md)).
- Launch-configuration checks, the symbolic all-threads stage (`--symbolic`,
  [docs/symbolic.md](docs/symbolic.md)), the static 32-bit address-overflow audit
  ([docs/overflow.md](docs/overflow.md)) and a differential fuzzer of library APIs against
  float64 references.
- `airlean kernel` for one kernel of a `.metal` file or a custom kernel
  ([docs/custom-kernels.md](docs/custom-kernels.md)) and `airlean prove` against a
  specification ([docs/prove.md](docs/prove.md)).
- The Python API and pytest plugin ([docs/api.md](docs/api.md)), the GitHub Action, SARIF and
  JSON output, PR mode and suppression files.
- Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable
  ([docs/lean.md](docs/lean.md)); a finding no Lean checker confirms is SUSPECT. How AIRLean's
  own results are checked is in [docs/validation.md](docs/validation.md).

Before 1.0.0 the contracts of [docs/compat.md](docs/compat.md#stability) may still change; each
change will be listed here.

### Changes to findings

- Untested hardware/OS builds (outside `doctor.TESTED`): findings resting on MEASURED hardware rules are now capped at `SUSPECT` by `verdictcheck` (`Verdict.hwGate`); tested builds (`Apple9` on macOS 27.2) and committed snapshots are unchanged.
- `regress_mlx4740_fft` report (`tests/golden/report/regress_mlx4740_fft.txt`): 2 proved-benign `SUSPECT` same-value write race groups dismissed by default (`analyze.dismiss_benign_races`, backed by `lean/AIRLean/BenignRaces.lean`); no `CONFIRMED` or `DEFINITE` findings changed.
- `B-inductor-argtie` and `B-inductor-misc` GPU gate snapshots (`tests/golden/gpu/B-inductor-argtie.json`, `tests/golden/gpu/B-inductor-misc.json`): moved from untiered `candidate` to `detected` (`CONFIRMED`) after routing target-harness functional candidates through the 3/3 + CPU + fresh-process triage gate (`airlean/targets/triage.py`, `verdictcheck` `observed` `harness` / `gpu-error`).
- `--oracle special` (`special-values`): graduated out of preview (`lean/AIRLean/Verdict/Guards.lean`, `tests/fixtures/lean_verdict_expected.json.gz`) after modelling documented IEEE 754-2019 and per-library NaN/Inf conventions directly in `fuzzcheck` (`lean/AIRLean/Fuzz/SpecialVal.lean`).
