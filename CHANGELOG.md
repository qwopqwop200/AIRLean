# Changelog

Notable changes per release. "Changes to findings" lists every change that moves a verdict of a
committed snapshot (`tests/golden/`, the GPU gate in `tests/golden/gpu/`, the ledger): a tier, a
finding, a not-analysed reason or the exact-input flag. One line per change: the case, what moved,
and why ([CONTRIBUTING.md](CONTRIBUTING.md)).

## 1.0.0

Released 2026-12-18. First stable release. Every stability contract in
[docs/compat.md](docs/compat.md#stability) (CLI, exit codes, findings schema v1, auxiliary v1 JSON
schemas, recording format 2.5, Python API, recorder C exports, and gate snapshots) now applies in
full.

### Highlights

- **Action required for pre-release runs:** re-run any untagged pre-1.0 (`0.1.0b1`) results under
  `1.0.0`, as verdict seals, hardware-measurement gating, and recorder commit-recheck rules were
  hardened before the `1.0.0` release.
- **New commands & integrations:** added `airlean completion` (bash/zsh/fish), `airlean diagnose`
  (non-tiered operational diagnostics), pytest plugin SARIF/JSON/HTML exports, `.airlean.toml`
  monorepo config discovery, expanded GitHub Action gates, and reproducible `macosx_15_0_arm64`
  wheels with bundled CaDiCaL and a CycloneDX 1.5 SBOM.
- **0 statically blocked Stage B kernels** across MLX 0.32.5 (19,723), PyTorch 2.15.0 MPS (19,455),
  and llama.cpp b13115 (1,643) via Metal 4.1 tensor ops, `coherent(device)`, 64-bit/float/ordered
  atomics, and extended texture support (distinct from per-launch runtime coverage, which still
  depends on exact inputs and time limits).
- **Preview checkers:** the 15 `--preview` checkers (including Metal 4 `tensor-op`) stay gated at
  `SUSPECT` by default until they complete a `1.x` minor release cycle with zero false positives.

### Details

- **Lean trust base & verdict sealing:** enforced Lean verdict seals (`AIRLEAN_SEAL_LOG`, 1-to-1
  claim matching) across all 8 verdict-sealing Lean executables and every pipeline, benchmark,
  export, and fuzzer confirmation path; expanded `hwGate` (`usesMeasuredEvidence`) to cap all
  hardware-measured rules/sources at `SUSPECT` on untested builds and disable host-measured tables
  on foreign-hardware recordings; propagated `ToolError`/`Mismatch` fail-closed across Stage B/C/D
  and `opcheck`; enforced `LEAN_ABORT_ON_PANIC=1` across all Lean spawns; hardened
  `scripts/lean_forbidden.py`; added soak, interpreter crosscheck, and 60-mutant verification
  scripts (`cd lean && lake env lean AxiomAudit.lean`).
- **Zero-FP semantic, fast-math, and non-interference hardening:** fixed `options:nil` fast-math
  recompilation; widened `SpecUlp` and `Fuzz/Check` bounds to match M4 measurements; reflected
  measured approximations in `airlean prove`; tainted values read from `SUSPECT` races; modelled
  threadgroup-scope fence/atomic ordering; aligned exited-lane `simdgroup_barrier` handling with
  Apple GPU semantics; fixed two's-complement wraparound in 32-bit overflow analysis; unioned live
  byte masks across shared-`MTLBuffer` sibling views; enforced single-dispatch/non-Apple brackets
  in `opcheck` and skipped `opcheck` under `--untrusted`.
- **Metal 4 ordering, recorder, and security:** `MTL4CommandBuffer` / `MTL4CommandAllocator` UAF
  fixes; commit-time re-check of private/indirect/ICB ranges; cleared tensor/range extents on
  `MTLBuffer` deallocation; left `SIGINT`/`SIGHUP` untouched so Python `KeyboardInterrupt` and
  `finally` blocks run unchanged; drained active command buffers in `mtlrec_rotate`; added
  `MTLREC_GUARD=1`, Seatbelt sandboxing for `analyze --untrusted`, streaming tar unpacking, and
  `rec pack` nested-path and shell-command redaction.
- **Schemas, golden snapshots, and targets:** added Draft 2020-12 JSON Schemas with `$id` URLs
  for `diff`, `stream`, `osv`, `diagnostics`, and `recording-v2`; added `B-torch201745` GPU gate
  and `kernels_stage8` CPU golden snapshots; added free Apple silicon target drivers (`webgpu`,
  `mlx-swift`, `slang`, `moltenvk`, `mlx-vlm`/`mlx-audio`, `tinygrad`, `llama.cpp`, and MLX
  bisect); made the test suite and `scripts/preflight.sh` `pytest-xdist`-safe.

### Changes to findings

- Added new golden snapshots `tests/golden/gpu/B-torch201745.json` (`sentinel_variant`, `CONFIRMED` numeric `pytorch#201745`) and `tests/golden/kernels_stage8.json` (locking `SpecUlp`, `depth2d` OOB, texture race, `simdgroup_barrier`, relaxed-flag race, `infinite-loop`, `non-resident`, `tensor-op-scope`, and `tensor-op-uniform` verdicts).
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `simd_bar_bug` (`barrier-divergence`, line 138) stays `suspect` (`rule: "simdgroup-barrier-divergence"`) because exited lanes (`if (tid >= n) return;`) do not block `simdgroup_barrier` on Apple GPUs (matching `threadgroup_barrier`); split-site and mixed-barrier divergence remain `definite` with independent `airlean-check` witness replay (`judgeSimdBarrier_confirmed`, `simdBarCheck_defOK`).
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `tex_race_bug` (`race`, lines 90 and 95) moved from `suspect` to `definite` (`rule: "race-texture"`) after promoting untainted intra-threadgroup exact-texel texture data races with independent `airlean-check` witness replay (`judgeTexRace_confirmed`, `texFnd_race_definite`).
- Metal 4 `dispatch-race`: pure Metal 4 compute-dispatch pairs in measured overlapping relations (`concurrent-encoder`, `cross-encoder-mtl4`, `cross-command-buffer`, `cross-queue`) without partial/`vis = 0` barriers now lift from `suspect` to `definite` based on M4 Pro 50-run measurements (`hazards.ordering_mtl4`, `MTL4_ORDERING`); mixed Metal 3/4 pairs, Metal 4 blits/ICBs, `vis = 0` barriers, and Metal 3 pairs alongside a Metal 4 queue remain `suspect`. No existing committed golden snapshots changed.
- `boundary-rows` (`Verdict/Guards.lean`, `Verdict/Observed.lean`, `airlean/fuzz/boundary.py`): graduated the row-replication boundary oracle out of preview; verified `boundary-rows` findings (control exact, CPU exact, reproduced in a fresh process) now report `CONFIRMED` without `--preview` (`C-boundary-rows-mlx0325` control remains clean).
- GPU gate snapshots (`tests/golden/gpu/`): refreshed 16 snapshots on M4 Pro — `B-mlx4740` drops 5 benign `SUSPECT` race findings in `rader_fft_mem_256_float2_float2` (no `CONFIRMED`/`DEFINITE` verdicts changed), `B-torch201745` renames its launch key from `torch.sdpa` to `sdpa`, and 14 `B-*`/`C-*` snapshots record additional distinct data-dependent launches analysed under Stage B deduplication with unchanged verdicts.

## 0.1.0b1

Untagged pre-1.0 development snapshot on `main` prior to the `1.0.0` release. It contains:

- `airlean check` / `record` / `analyze`: runs a program unchanged, records every Metal compute
  dispatch with its data, and replays each launch on the GPU under the shader validation layer
  (out-of-bounds accesses, races whose results vary) and in a Lean 4 evaluator of the compiled
  AIR (thread-local out-of-bounds accesses, missing barriers, uninitialised reads, integer
  overflow, barrier divergence) ([docs/usage.md](docs/usage.md)).
- Launch-configuration checks, the symbolic all-threads stage (`--symbolic`,
  [docs/symbolic.md](docs/analyses.md#symbolic-execution-stage-c-airleansymb)), the static 32-bit address-overflow audit
  ([docs/overflow.md](docs/analyses.md#static-32-bit-address-overflow-analysis-airleanoverflow)) and a differential fuzzer of library APIs against
  float64 references.
- `airlean kernel` for one kernel of a `.metal` file or a custom kernel
  ([docs/custom-kernels.md](docs/custom-kernels.md)) and `airlean prove` against a
  specification ([docs/prove.md](docs/analyses.md#prove-mode-airlean-prove)).
- The Python API and pytest plugin ([docs/api.md](docs/api.md)), the GitHub Action, SARIF and
  JSON output, PR mode and suppression files.
- Every CONFIRMED and DEFINITE verdict is decided by a Lean 4 executable
  ([docs/lean.md](docs/lean.md)); a finding no Lean checker confirms is SUSPECT. How AIRLean's
  own results are checked is in [docs/benchmark.md](docs/benchmark.md#validation).

Prior to `1.0.0`, stability contracts were not yet frozen.

### Changes to findings

- Untested hardware/OS builds (outside `doctor.TESTED`): findings resting on MEASURED hardware rules are now capped at `SUSPECT` by `verdictcheck` (`Verdict.hwGate`); tested builds (`Apple9` on macOS 27.2) and committed snapshots are unchanged.
- `regress_mlx4740_fft` report (`tests/golden/report/regress_mlx4740_fft.txt`): 2 proved-benign `SUSPECT` same-value write race groups dismissed by default (`analyze.dismiss_benign_races`, backed by `lean/AIRLean/Model/BenignRaces.lean`); no `CONFIRMED` or `DEFINITE` findings changed.
- `B-inductor-argtie` and `B-inductor-misc` GPU gate snapshots (`tests/golden/gpu/B-inductor-argtie.json`, `tests/golden/gpu/B-inductor-misc.json`): moved from untiered `candidate` to `detected` (`CONFIRMED`) after routing target-harness functional candidates through the 3/3 + CPU + fresh-process triage gate (`airlean/targets/triage.py`, `verdictcheck` `observed` `harness` / `gpu-error`).
- `--oracle special` (`special-values`): graduated out of preview (`lean/AIRLean/Verdict/Guards.lean`, `tests/fixtures/lean_verdict_expected.json.gz`) after modelling documented IEEE 754-2019 and per-library NaN/Inf conventions directly in `fuzzcheck` (`lean/AIRLean/Fuzz/SpecialVal.lean`).
