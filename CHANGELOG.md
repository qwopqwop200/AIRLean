# Changelog

Notable changes per release. "Changes to findings" lists every change that moves a verdict of a
committed snapshot (`tests/golden/`, the GPU gate in `tests/golden/gpu/`, the ledger): a tier, a
finding, a not-analysed reason or the exact-input flag. One line per change: the case, what moved,
and why ([CONTRIBUTING.md](CONTRIBUTING.md)).

## Unreleased

- **Hardened Lean trust base & self-verification:** sealed verdict verification across all 12 Lean executables (`AIRLEAN_SEAL_LOG`, atomic single-write sealing, concrete validation kernel binding), `code_id` and `launch_signature` coverage of `compile_options`, `function_tables`, and `preloaded_libraries`, `scripts/lean_soak.py` (12/12 executables with unmutated self-checks), `scripts/lean_interp_crosscheck.py` (10 deciders), `scripts/lean_mutants.py` (60 mutants across all 12 executables, 100% kill rate), and restored `AIRLEAN_LEANDIFF` capture with Stage 7/8 cases.
- **Metal 4, recorder, and pipeline hardening:** `MTL4CommandBuffer` / `MTL4CommandAllocator` UAF fixes, commit-time re-check of private/indirect/ICB ranges, `opaque_pass` and `ml_dispatch` wired into `Rec/Trace.lean` and `HazardRules.lean`, depth-2/3 `"in": "resource"` pointer fixups end-to-end, `--untrusted` sandbox & `.blobs`/JSONL DoS guards, and schema-v1 alignment for `airlean merge` and `airlean stream`.
- **Schemas, golden snapshots, and docs:** added Draft 2020-12 JSON Schemas for `diff`, `stream`, `osv`, and `diagnostics`; added `B-torch201745` GPU gate snapshot and `kernels_stage8` CPU golden snapshot; made the test harness and `scripts/preflight.sh` `pytest-xdist`-safe; synced `docs/lean.md` with all `AxiomAudit.lean` theorems and Lean modules.

### Changes to findings

- Added new golden snapshots `tests/golden/gpu/B-torch201745.json` (`sentinel_variant`, `CONFIRMED` numeric `pytorch#201745`) and `tests/golden/kernels_stage8.json` (locking `SpecUlp`, `depth2d` OOB, texture race, `simdgroup_barrier`, relaxed-flag race, `infinite-loop`, `non-resident`, `tensor-op-scope`, and `tensor-op-uniform` verdicts); no existing committed verdicts changed.
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `simd_bar_bug` (`barrier-divergence`, line 138) moved from `suspect` to `definite` (`rule: "simdgroup-barrier-divergence"`) after promoting untainted per-SIMD-group `simdgroup_barrier` divergence with independent `airlean-check` witness replay (`judgeSimdBarrier_confirmed`, `simdBarCheck_defOK`).
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `tex_race_bug` (`race`, lines 90 and 95) moved from `suspect` to `definite` (`rule: "race-texture"`) after promoting untainted intra-threadgroup exact-texel texture data races with independent `airlean-check` witness replay (`judgeTexRace_confirmed`, `texFnd_race_definite`).
- Metal 4 `dispatch-race`: pure Metal 4 compute-dispatch pairs in measured overlapping relations (`concurrent-encoder`, `cross-encoder-mtl4`, `cross-command-buffer`, `cross-queue`) without partial/`vis = 0` barriers now lift from `suspect` to `definite` based on M4 Pro 50-run measurements (`hazards.ordering_mtl4`, `MTL4_ORDERING`); mixed Metal 3/4 pairs, Metal 4 blits/ICBs, `vis = 0` barriers, and Metal 3 pairs alongside a Metal 4 queue remain `suspect`. No existing committed golden snapshots changed.
- `boundary-rows` (`Verdict/Guards.lean`, `Verdict/Observed.lean`, `airlean/fuzz/boundary.py`): graduated the row-replication boundary oracle out of preview; verified `boundary-rows` findings (control exact, CPU exact, reproduced in a fresh process) now report `CONFIRMED` without `--preview` (`C-boundary-rows-mlx0325` control remains clean).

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
