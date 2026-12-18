# Changelog

Notable changes per release. "Changes to findings" lists every change that moves a verdict of a
committed snapshot (`tests/golden/`, the GPU gate in `tests/golden/gpu/`, the ledger): a tier, a
finding, a not-analysed reason or the exact-input flag. One line per change: the case, what moved,
and why ([CONTRIBUTING.md](CONTRIBUTING.md)).

## 1.0.0

Released 2026-12-18. First stable release (re-run any pre-release `0.1.0b1` results under `1.0.0`,
as verdict seals, hardware-measurement gating, and recorder commit-recheck rules were hardened
before tagging). Every stability contract in [docs/compat.md](docs/compat.md#stability) (CLI,
exit codes, findings schema v1, auxiliary v1 JSON schemas, recording format 2.5, Python API,
recorder C exports, and gate snapshots) now applies in full; the 15 `--preview` checkers (including
Metal 4 `tensor-op`) stay gated at `SUSPECT` by default until graduated in a `1.x` minor release.

- **Hardened Lean trust base & self-verification:** sealed verdict verification across all 8 verdict-sealing Lean executables (of 12 runtime deciders; `AIRLEAN_SEAL_LOG`, atomic single-write sealing, 1-to-1 claim matching, concrete validation kernel binding, covering `run_pipeline`, `bench.run_fixture`, `export.interpreter`, and non-pipeline confirmation paths `random-ops`, `layout-mismatch`, `large-stride`, `targets.triage`, and `ggml_audit`), `code_id` and `launch_signature` coverage of `compile_options`, `function_tables`, and `preloaded_libraries`, expanded `hwGate` (`usesMeasuredEvidence`) capping all hardware-measured rules/sources/math-tables at `SUSPECT` on untested builds and disabling host-measured tables on foreign-hardware recordings, fail-closed propagation of `ToolError`/`Mismatch` across Stage B and auxiliary AIR loaders, tightened `scripts/lean_forbidden.py` interpolation scanning, `scripts/lean_soak.py` (12/12 executables with unmutated self-checks), `scripts/lean_interp_crosscheck.py` (10 deciders), `scripts/lean_mutants.py` (60 mutants across all 12 executables, 100% kill rate), expanded monitor/finder/shadow/evaluator-as-model proofs (`694` unique listed theorems and `55,349` library constants audited with zero `sorry` and only the three standard axioms), and restored `AIRLEAN_LEANDIFF` capture with Stage 7/8 cases.
- **Zero-FP semantic, fast-math, and non-interference hardening:** fixed `options:nil` fast-math recompilation, widened `SpecUlp` and `Fuzz/Check` bounds to match M4 hardware measurements, reflected measured approximations in `airlean prove`, tainted values read from `SUSPECT` races, modelled threadgroup-scope fence/atomic ordering, aligned exited-lane `simdgroup_barrier` handling with Apple GPU semantics, fixed two's-complement wraparound in 32-bit overflow analysis, unioned live byte masks across shared-`MTLBuffer` sibling views in non-interference checks (`x.chunk(2)`), enforced single-dispatch/non-Apple brackets in `opcheck` (`opCpuCheckRule`), and hardened `rec pack` nested-path redaction and recorder crash-safe line/blob tail truncation and `SIGUSR1` exec/spawn cleanup.
- **0 statically blocked Stage B kernels across MLX, PyTorch MPS, and llama.cpp:** modelled `coherent(device)` system-coherent loads and stores, non-cooperative `dv`/`tg` `matmul2d::run`, Metal 4.1 packed numeric & MX multi-plane tensor ops (`fp8e4m3`, `fp8e5m2`, `fp4e2m1`, `ue8m0`), bit-exact `matmul2d`/`convolution2d` integer & mixed-float paths, `simdgroup_matrix` private-memory/transpose tracking, `llvm.minimum`/`maximum`, `llvm.vector.reduce.*`, `nearbyint`/`roundeven`/`powi`, 64-bit/float/ordered atomics, read-only constant address-space write checks, 128-bit integers, boolean vector bitcasts, aggregate `freeze`, and extended texture ops — reaching **0 statically blocked kernels** across MLX 0.32.5 (19,723), PyTorch 2.15.0 MPS (19,455), and llama.cpp b13115 (1,643) (distinct from per-launch runtime coverage, which still depends on exact inputs and time limits).
- **Metal 4 ordering, recorder, and pipeline:** `MTL4CommandBuffer` / `MTL4CommandAllocator` UAF fixes, commit-time re-check of private/indirect/ICB ranges, `opaque_pass` and `ml_dispatch` wired into `Rec/Trace.lean` and `HazardRules.lean`, stage-exact & visibility-aware Metal 4 barriers/fences in `CmdOrder`, `MTLHeap` / `makeAliasable` / buffer-backed texture / ICB-range aliasing hazards, opt-in `MTLREC_GUARD=1` host-GPU race tracking, Metal 4 `EventSync` and `q_signal` API rules, depth-2/3 `"in": "resource"` pointer fixups, Stage A texture/indirect chaining, adaptive & 2D/3D/penultimate TG sampling, `--untrusted` Seatbelt sandbox & `.blobs`/JSONL DoS guards, and schema-v1 alignment for `airlean merge` and `airlean stream`.
- **Fuzzer, diagnostics, CLI UX, and new targets:** coverage-guided kernel/FC harvesting, broader view/rank/dtype/graph/ggml fuzzing, automatic recording replay for nondeterministic SUSPECT fuzz cases, cross-framework precision-loss triage, `.airlean.toml` monorepo config discovery, `airlean completion`, `airlean diagnose`, pytest plugin SARIF/JSON/HTML exports, expanded `action.yml` gates, reproducible macOS arm64 wheel + bundled CaDiCaL + CycloneDX SBOM, and new free Apple Silicon target drivers (`webgpu`/wgpu/Dawn, `mlx-swift`, `slang`, `moltenvk`, `mlx-vlm`/`mlx-audio`, `tinygrad`, `llama.cpp`, and MLX commit bisect).
- **Schemas, golden snapshots, and docs:** added Draft 2020-12 JSON Schemas for `diff`, `stream`, `osv`, and `diagnostics`; added `B-torch201745` GPU gate snapshot and `kernels_stage8` CPU golden snapshot; made the test harness and `scripts/preflight.sh` `pytest-xdist`-safe; synced `docs/lean.md` with all `AxiomAudit.lean` theorems and Lean modules.

### Changes to findings

- Added new golden snapshots `tests/golden/gpu/B-torch201745.json` (`sentinel_variant`, `CONFIRMED` numeric `pytorch#201745`) and `tests/golden/kernels_stage8.json` (locking `SpecUlp`, `depth2d` OOB, texture race, `simdgroup_barrier`, relaxed-flag race, `infinite-loop`, `non-resident`, `tensor-op-scope`, and `tensor-op-uniform` verdicts).
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `simd_bar_bug` (`barrier-divergence`, line 138) stays `suspect` (`rule: "simdgroup-barrier-divergence"`) because exited lanes (`if (tid >= n) return;`) do not block `simdgroup_barrier` on Apple GPUs (matching `threadgroup_barrier`); split-site and mixed-barrier divergence remain `definite` with independent `airlean-check` witness replay (`judgeSimdBarrier_confirmed`, `simdBarCheck_defOK`).
- `kernels_stage8` (`tests/golden/kernels_stage8.json`): `tex_race_bug` (`race`, lines 90 and 95) moved from `suspect` to `definite` (`rule: "race-texture"`) after promoting untainted intra-threadgroup exact-texel texture data races with independent `airlean-check` witness replay (`judgeTexRace_confirmed`, `texFnd_race_definite`).
- Metal 4 `dispatch-race`: pure Metal 4 compute-dispatch pairs in measured overlapping relations (`concurrent-encoder`, `cross-encoder-mtl4`, `cross-command-buffer`, `cross-queue`) without partial/`vis = 0` barriers now lift from `suspect` to `definite` based on M4 Pro 50-run measurements (`hazards.ordering_mtl4`, `MTL4_ORDERING`); mixed Metal 3/4 pairs, Metal 4 blits/ICBs, `vis = 0` barriers, and Metal 3 pairs alongside a Metal 4 queue remain `suspect`. No existing committed golden snapshots changed.
- `boundary-rows` (`Verdict/Guards.lean`, `Verdict/Observed.lean`, `airlean/fuzz/boundary.py`): graduated the row-replication boundary oracle out of preview; verified `boundary-rows` findings (control exact, CPU exact, reproduced in a fresh process) now report `CONFIRMED` without `--preview` (`C-boundary-rows-mlx0325` control remains clean).
- GPU gate snapshots (`tests/golden/gpu/`, `bugdb/*/gate/`): refreshed 16 snapshots on M4 Pro — `B-mlx4740` drops 5 benign `SUSPECT` race findings in `rader_fft_mem_256_float2_float2` (no `CONFIRMED`/`DEFINITE` verdicts changed), `B-torch201745` renames its launch key from `torch.sdpa` to `sdpa`, and 14 `B-*`/`C-*` snapshots record additional distinct data-dependent launches analysed under Stage B deduplication with unchanged verdicts.

## 0.1.0b1

Pre-1.0 public beta snapshot (prior to the tagged `1.0.0` release). It contains:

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
