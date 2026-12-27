# Lean 4 proofs and deciders

AIRLean's analysis pipeline (CLI, recording reader, AIR evaluator, Metal host coordination,
inter-dispatch hazard analysis, Wave 1-9 checkers, reporting, and verdict logic) runs in compiled
Lean 4 (`lean/`). Every `CONFIRMED` or `DEFINITE` finding is decided by a compiled subcommand of
`airlean-bin` backed by machine-checked theorems.

**The theorems are about Lean models, not the whole tool.** They prove soundness for the
definitions in `lean/AIRLean/` (AIR integer/float/memory semantics, threadgroup scheduling,
barriers, command ordering, verdict rules). Some links to executable code are proved (clean
scheduler runs `Group.loop_run`, monitor step `MonitorSound.mstep_o`, finder loop invariants
`runTg_defOK` / `runTg_hz_mono`); others remain in the trusted computing base (TCB) and are
tested or measured: recording capture (`interpose.m`), GPU host (`metal_host.m`), Metal driver
and hardware, full AIR parser parity, and concrete `EvalDriver.runTg` execution. A defect in the
TCB can invalidate a verdict while every theorem remains true.

- [Build layout and proof separation](#build-layout-and-proof-separation)
- [What Lean decides](#what-lean-decides)
- [Trust base](#trust-base)
- [Theorems](#theorems)
- [Stage B conditions, assumptions, and trust records](#stage-b-conditions-assumptions-and-trust-records)
- [Not done](#not-done)
- [Axioms](#axioms)

## Build layout and proof separation

```bash
airlean setup --lean                           # lake build: AIRLean proofs + airlean-bin
airlean doctor                                 # checks airlean-bin (22 subcommands) freshness
cd lean && lake build airlean-test             # 13 test/generator subcommands
cd lean && lake exe airlean-test native-suite  # 37 compiled native Lean suites (~0.2 s CPU)
```

`lean/` is a Lean 4.34.1 Lake project with zero dependencies beyond Lean core (no Mathlib):
`546` `.lean` files (`187,142` lines) total, `504` files (`172,940` lines) under `lean/AIRLean/`.

`lean/lakefile.toml` builds two multicall executables:

- `airlean-bin` (`defaultTargets`, `321` reachable files / `96,562` lines): dispatches 22
  subcommands (`airlean.lean.PROD_SUBCMDS` / `EXES`):
  - 8 verdict-sealing subcommands (write `AIRLEAN_SEAL_LOG` records verified by `verdictcheck`):
    `verdictcheck`, `airlean-check`, `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`,
    `overflowcheck`, `leaneval` (`--symb`).
  - 5 evaluator/prover/RPC subcommands: `coveragecheck`, `nancheck`, `monitorcheck`, `proveCheck`,
    `wavecheck` (`57` persistent JSON-RPC ops covering Waves 1-9 at ~0.1 ms warm latency).
  - 6 Core Engine subcommands: `reportcmd`, `enginecmd`, `reccmd`, `hazardextcmd`,
    `explainperfcmd`, `utilcmd`.
  - 3 native CLI/container subcommands: `metallibparse`, `nativecli`, `cli`.
- `airlean-test` (not shipped in wheels): dispatches 13 test subcommands (`accesscheck`,
  `evaltest`, `memcheck`, `recread`, `intcheck`, `boundsgen`, `airparse`, `grouptest`,
  `floatcheck`, `shadowcheck`, `symbenum`, `drtest`, and `native-suite` with `37` suites built
  with `moreLeancArgs = ["-O0"]`).

Shared IR infrastructure and strict runtime/proof separation:

- `AIRLean/JsonUtil.lean` + `Cmd/JsonRpc.lean` share JSON codecs and batch IPC across subcommands.
- `AIRLean/IR/LowerDefs.lean` + `IR/Lower.lean` provide canonical Core AIR lowering and
  equivalence proofs.
- `AIRLean/IR/EvalDomainDefs.lean` + `IR/EvalDomain.lean` share vector, aggregate, GEP, integer,
  and CFG domain lifting across evaluators.
- `AIRLean/IR/CoreExecDefs.lean` + `IR/CoreExec.lean` provide the policy-parameterized BV
  execution core shared by `Symb/SymEval.lean` and `Prove/Exec.lean`.
- Runtime `*Defs` / `*Core` / `*Keys` modules keep proof-only modules (`FloatProof*`,
  `TaintNIFull`, `CmdOrderFastComplete`, `RelSim`, `LoopSummary`, etc.) out of `AirleanBin`.
- All Metal/OS FFI stays outside Lean's TCB in standalone Objective-C `lean/ffi/metal_host.m`,
  called strictly over `IO.Process` JSON.

`airlean/lean.py` verifies `.airlean` SHA-256 bundle stamps (Lean sources, `airlean-bin`,
`libleanshared.dylib`); installed wheels never invoke `lake`. CI (`.github/workflows/ci.yml`,
`Lean proofs`) runs `scripts/audit.py --forbidden lean`, `lake build`, `AxiomAudit.lean`,
`StatementsAudit.lean`, `leanchecker AIRLean`, `leanchecker Cmd`, `airlean-test native-suite`,
`scripts/lean_verify.py crosscheck` (`28` golden cases across 10 deciders), and the 8-mutant
`--proof-only` subset of `scripts/lean_verify.py mutants` (`67` total mutants locally).

## What Lean decides

Every `CONFIRMED` or `DEFINITE` finding comes from a Lean 4 decider with no Python fallback and no
bypass switch. `Verdict/Guards.lean` caps any unchecked finding at `SUSPECT`. Searches in Stage B
(`Sem/Finder.lean`), Stage C (`Symb/Search.lean`), and prove mode only propose; deciders assign
tiers. No analysis uses an SMT solver: SAT answers come from CaDiCaL with LRAT proofs checked by
Lean's verified `Std` checker, or models Lean evaluates directly.

### Deciders and what each rests on

| Verdict | Search | Lean decider | Proved | Measured / assumed | Tested only |
|---|---|---|---|---|---|
| Stage B faults (OOB, null/dead, div-by-zero, `sdiv` overflow, `unreachable`, poison use) | `leaneval` (`Sem/Finder.lean`) | `airlean-check` + `monitorcheck` (for 9 monitored kinds) | `MonitorSound.finding_definite_bits`, `ShadowSound`, `MemShadow*Sound`, `FinderBridgeSound`, `FinderSound*`, `Tensor`, `RaceDetSound`, `Replay.judge_confirmed` | A-REPLAY, A-OBE, `--math`/`--rcp` tables, fp32 FTZ | Calls/frames, full-schedule `RaceDet` replay, differential parity vs GPU, recording I/O |
| Stage B races, barrier divergence, misaligned, inactive-lane, stale tensor | `leaneval` | `airlean-check` (`Check/Race.lean`, `SyncRace.lean`, `Replay.lean`) | `racy_unordered`, `items_loop`, `exec_raceFree`, `judge_relaxed`, `judgeSync_sound`, `judgeRace_*` | A-RLX, A-SIMD, A-REPLAY | `everyText` parity, trace non-interference |
| Stage C `DEFINITE` (`--symbolic`) | `leaneval --symb` (`Symb/Search.lean`, `Sizes.lean`) | `Symb.solve` + LRAT (`leaneval` / `symbcheck`) | `holds_of_check_opt`, `concrete_sound_of_check_opt`, `gepOK_concrete`, `privOK_concrete`, `TabSound` (`coneOKB_iff`, `tabQuery_*`) | Trust base only | Recording reader, AIR parser, `Search.lean` setup (unproved fallbacks capped `SUSPECT`) |
| Inter-dispatch hazards (dispatch/host race, launch limit, GPU error, unwritten read) | `Hazard/` + `hazardextcmd` | `hazardcheck` | `CmdOrder.definite_sound`, `verdictFast_eq`, `pairs_complete`, `race_definite`, `conflict_definite`, `capTier_strong` | A-CMD, hardware profile ordering rules | Supplied access sets and AIR facts |
| Metal API (UAF, concurrent use, validation) | Recording events (`RecReader.lean`) | `apicheck` | `definite_sound`, `excluded_access`, `concurrent_sound`, `residency_complete` | A-OBS, A-REPORT, A-RETAIN, A-RES, A-ACCESS | AIR facts (`quiet`, `uses`) |
| Stage A/D `CONFIRMED`, tier/preview/hw gates, seals, build-fail, kernel-identity, grid-wrap, float-CAS lint | `Pipeline.lean`, `MetalHost.lean`, `leaneval`, `EngineCmd` | `verdictcheck` | `Guards`, `Diffexec`, `StageA`, `StageD`, `Seal`, `BuildFail`, `KernelIdentity`, `Lint`, `Observed` (`15` paths) | GPU observations, `HwProfiles`, `2^32` grid wrap | JSON/wire codecs, producer honesty |
| Fuzz value `CONFIRMED` | `AIRLean/Fuzz/` | `fuzzcheck` + `verdictcheck` `fuzz` gate | `judge_num_sound`, `Bounds`, `Flush.dotU_sound`, `FuzzGate.rule_confirmed` | Library ULPs, flush slack, exp model | Winograd tile term; addmm/masked/quant underflow |
| 32-bit index overflow `DEFINITE` | Interval check + `Overflow/Search.lean` (LRAT) | `overflowcheck` | `inv_sound`, `clean_sound`, `run_sound`, `definite_sound`, `LowerProof`/`LowerSpec`, `DemandedGuard` | Trust base only | AIR parser, lowering composition, interval heuristic |
| NaN origin, precision sites (leads / `SUSPECT`) | `AIRLean/Nan/` + `leaneval --births`/`--precision` | `nancheck` | `origin_named`, `birth_impossible`, `site_reported` | Trust base only | Snapshot counts, `Nan/Run.lean` values |
| Coverage block, `--require-coverage` | `Pipeline.lean` (`Coverage/`) | `coveragecheck` | `full_iff`, `accounted`, `below_complete`, `appleReplayed_replayed` | Trust base only | Per-launch Stage B summary |
| `airlean prove`: `PROVED` | `proveCheck` | `proveCheck` | `prove_sound*`, `prove_sound_terminates_*`, `proveEquiv_sound*`, `checkUniversalSafetyB_sound`, `checkFpErrorCert_sound` | Trust base + spec assumptions | AIR parser, spec elaboration |
| Wave 1-9 audits, gates, litmus (`metallib-audit`, `hw-litmus`, `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, `check-batch-invariant`, `--target-profile`, `--abi-schema`) | `NativeCli.lean`, `NativeChecks.lean` | `wavecheck` (`57` RPCs) | Per-module theorems in [Wave 1-9 checkers and pure-Lean core engines](#wave-1-9-checkers-and-pure-lean-core-engines) | `HwProfiles`, GPU litmus histograms, `--cpu-ref`, recorded traces | `Cmd/WaveCheck.lean` JSON codecs, `interpose.m`, `metal_host.m` |

### SUSPECT by design

These findings stay `SUSPECT` because neither Metal nor the hardware guarantees the stronger
claim ([analyses.md](analyses.md#suspect-by-design)):

| Class | Lean rule |
|---|---|
| Apple `/System/` code (MPS, MPSGraph) | `cap_apple` and `Guards.violation_apple` block all strong verdicts |
| Approximate operation in address, branch, or divisor | Replay turns it to poison (`unknown_approx`, `approxOps_udiv`, `approxOps_denormal`); monitor taints `apx`. Only `--math`, verified FTZ `--rcp`, and `SpecUlp` intervals restore exactness |
| Fault after a dropped OOB store | A-REPLAY drops the store and makes loads unknown (`unknownLoads_load`); earlier or load-independent faults still confirm |
| Spin-wait released only by a later TG | `Progress.obe_hang`: replay returns "cannot check" |
| Schedule-dependent values | Atomic RMW return tainted (`rmw_old_values_differ`); identical-byte write/write benign (`BenignRaces.flush_sound`); intra-SIMD pairs excluded (A-SIMD); returned threads do not block barriers |
| Data-only overflow, `garbage * exact 0`, inactive-lane constant fill | `Rules.badUseTier` keeps stored-data overflow `SUSPECT`; `mulSh` taints `garbage * 0` |
| Texture fault / non-buffer-backed texel value | OOB texture accesses are defined (MSL 2.2); non-buffer-backed texels stay unknown (`texel_known`) |
| `precision-loss` / GPU-only `DEFINITE` | `nancheck` emits leads; GPU observations cap at `CONFIRMED` |

Temporarily `SUSPECT` until closed in [Not done](#not-done):

| Class | Why it stays `SUSPECT` now |
|---|---|
| Fast fp32 division without `--rcp` | `airlean-check` keeps the quotient unknown unless `--rcp` is passed on a verified FTZ profile (`FastDiv.fdiv`). |
| Sync races on incomplete traces | `Check/SyncRace.lean` requires clean completion and untruncated sync traces; stopped/parked TGs, tainted branches before fences, and non-`mem_device` `mem_flags` stay conservatively `SUSPECT`. |
| Value-dependent `simdgroup_matrix` without `--math` | Replay and monitor treat unmeasured matrix products as unknown (`mmaUnknown`, `unknownSh`). |
| Replays past resource limits | Caps (`--max-bytes` 256 MiB, `--max-steps` 2M, `--max-moves` `2^28`, `--max-trace` `2^20`, `--max-releases` `1,024`, call depth `256`) return "cannot check". |

### Tool failures (exit 4)

A Lean decider never degrades its own failure into `SUSPECT`. AIRLean exits 4 when a required
binary is missing or stale, crashes/times out/returns unreadable output, or disagrees with a
search (`airlean.lean.disagree`: replay refutes a `DEFINITE` finding, monitor drops it on a
complete run, or a SAT model violates its query; pytest raises `airlean.lean.Mismatch`).

## Trust base

To trust a `CONFIRMED` or `DEFINITE` verdict, you trust these six items (not search heuristics and
not CaDiCaL, whose wrong answers are rejected by the deciders or exit 4):

1. Lean 4 kernel and three standard axioms: `propext`, `Classical.choice`, `Quot.sound` (checked
   by `AxiomAudit.lean`, `StatementsAudit.lean`, and `leanchecker`).
2. Lean compiler and runtime (`libleanshared.dylib`): executes compiled deciders and `Std`'s LRAT
   checker; zero `implemented_by`, `extern`, or `unsafe` in project code.
3. Apple `metal` compiler and `metal-opt -S` disassembler: for `.metallib` launches on disk,
   `airlean-check` verifies the file SHA-256 against the recording's library manifest, extracts the
   kernel's bitcode slice from the `MTLB` container (`Rec/Metallib.lean`), checks `bitcode_sha256`,
   and compares `metal-opt -S` output against `air_path` after stripping module IDs. Runtime MSL
   trusts `metal`.
4. Recorder, standalone Metal host, and macOS/Metal runtime & hardware: `airlean/interpose.m`
   (`DYLD_INSERT_LIBRARIES`) captures launches, snapshots, and events; `lean/ffi/metal_host.m`
   (strictly outside Lean's TCB) executes GPU replays over `IO.Process` JSON; GPU-observed
   verdicts and empirical probes trust Apple's Metal driver, validation layers, and silicon.
5. Models and empirical hardware profiles: theorems prove soundness for Lean's models of LLVM 14
   `BitVec`, IEEE/Apple floats, threadgroup interleavings, Metal command ordering, and numeric
   bounds. Empirical assumptions are measured in [apple-gpu.md](apple-gpu.md) and gated per chip
   in `lean/profiles/*.json`.
6. Tested-only links:
   - Recording reader filesystem I/O and gzip/LZ4 decompression parity (`Rec/ReaderProof.lean`,
     `Rec/Sha256Proof.lean`, `Rec/Blobs.lean`, `Rec/DeciderCert.lean`, `Rec/Cert.lean` prove path
     confinement, `.blobs` header/manifest/shuffle involutions, overlay bounds, SHA-256, and
     certificate tier invariants).
   - Full LLVM 14 parser grammar (`IR/ParseProof.lean` proves lexer bounds/fuel/determinism,
     `CanonTy` and fixed-token roundtrips, and `parseModule` structural well-formedness).
   - Concrete `EvalDriver.runTg` execution parity against the GPU (`airlean-test native-suite`,
     `tests/test_airlean.py`, `lean_verify.py crosscheck`). Parallel TG execution (`tg_threads > 1`)
     is kept out of the `DEFINITE` trust base: any finding, `unwritten` use, or stop triggers
     sequential re-execution (`LeanEval.recheckPar`) and exits 4 on any mismatch
     (`recheckParVerdict_definite_agreed`).
   - Facts passed between pipeline stages and deciders, and gaps listed in [Not done](#not-done).

## Theorems

Every constant in `AIRLean` (`2,113` listed theorems, `106,409` constants) uses only the three
standard axioms; `StatementsAudit.lean` additionally audits `77` headline `Prop` contracts, `57`
`Trust.citedTheorems`, `43,138` core theorems (`TrustedClosure`), and `1,752` `Cmd` constants.
Guard-level lemmas in `Verdict/Guards.lean` and `Verdict/Observed.lean` prove properties of the
Lean checklist predicates rather than physical hardware sufficiency.

### Shared IR, lowering, parser, and bitcode

| Module(s) | Headline theorems & guarantees |
|---|---|
| `IR/Lower.lean` (`LowerDefs.lean`) | `canonICmp_intSpec_eq`, `canonICmp_concrete_eq`, `canonFCmp_float_eq`, `parseConvert_spec`, `classifyIntrinsic_*_iff`, `lowerIntMinMax_sem`, `lowerIntClamp_sem`, `lowerAirAbs_sem`, `lowerExpect_sem`: canonical comparisons, intrinsic classification, and Core AIR lowering preserve concrete and `IntSpec` semantics. |
| `IR/EvalDomain.lean` (`EvalDomainDefs.lean`) | `liftVec{1,2,3,N}M_rel`, `evalShuffleM_rel`, `extractAggAt_rel`, `insertAggAt_rel`, `evalClamp_rel`, `evalMinMax3_rel`, `evalMedian3_rel`, `evalHadd_rel`, `evalSatAddSub_rel`, `evalMulHi_rel`, `evalFunnelShift_rel`, `evalRotate_rel`, `evalIntConvert_rel`, `applyMovesM_rel`: relational soundness of shared vector, aggregate, integer, GEP, and phi/CFG domain lifting. |
| `IR/CoreExec.lean` (`CoreExecDefs.lean`) | `noOvf_{s,u}{add,sub,mul}_iff`, `noOvfCond_*_sound`, `shiftInRangeCond_sound`, `divZeroCond_sound`, `sdivOvfCond_sound`, `oob66Cond_sound`, `icmpCore_sound`, `icastCore_sound`, `intBinCore_sound`: policy-parameterized BV execution core proving overflow, shift, division, OOB, comparison, and cast conditions for `Symb/SymEval` and `Prove/Exec`. |
| `IR/ParseProof.lean`, `IR/WF.lean` | Lexer totality/fuel/determinism (`tokenize_fuel_sufficient`), keyword & `CanonTy` roundtrips (`parseTy_tokens_roundtrip`), and `parseModule` well-formedness (`parseModule_blocks_terminated`, `parseModule_fn_names_nodup`, `wfCFG_terminators_sound`). |
| `IR/Kernel.lean`, `IR/Devirt.lean`, `IR/CFG.lean` | Reachable kernel extraction closure (`parseKernel_closed`), VFT devirtualization switch equivalence (`cases_iff`), and CFG post-dominator region closure (`closedB_iff`). |
| `IR/Metallib.lean`, `IR/Bitcode.lean`, `IR/BitcodeLift.lean` | Pure-Lean total `MTLB` slicing (`parseMetallib_slices_in_bounds`), LLVM bitcode VBR/abbrev decoding (`bitReader_vbr_terminates`), and fail-closed bitcode lifting (`liftBitcode_failClosed_unknownOp`). |
| `IR/Reduce.lean`, `IR/WTO.lean`, `IR/CpuIrNorm.lean` | CFG-preserving backward slicing (`backwardSlice_preserves_target`), Bourdoncle WTO loop invariants (`checkLoopInvCertB_sound`), and idempotent CPU-IR normalization (`stripHostAttrs_idempotent`). |

### Concurrency, scheduling, and witness replay

| Module(s) | Headline theorems & guarantees |
|---|---|
| `Model/Epoch.lean`, `Model/EpochSeq.lean`, `Model/Phases.lean`, `Model/PhasesLast.lean` | Per-interval and multi-phase schedule independence (`final_unique`, `seq_sound`, `phased_seq_det`, `phased_detL`): non-conflicting measured sequential access sets imply identical final states across all interleavings. |
| `Model/Atomics.lean`, `Model/BenignRaces.lean` | Commuting RMWs & identical last-value plain writes preserve schedule independence (`atomic_final_unique`, `flush_sound`, `tas_final`), while RMW return values depend on schedule (`rmw_old_values_differ`). |
| `Model/Barriers.lean`, `Model/Grid.lean`, `Model/Progress.lean` | Uniform barriers guarantee termination (`barrier_progress`, `barrier_deadlock`, `apple_terminates`); disjoint TG device footprints yield grid determinism (`grid_phased_det`); OBE forward progress and hang (`obe_terminates`, `obe_hang`). |
| `Model/Simd.lean`, `Model/SimdOrder.lean`, `Model/SimdPhases.lean` | Lock-step ordering across reconvergence points (`lockstep_order`, `arms_both_orders`) and weaker intra-SIMD `PhaseRaceFree` across collectives (`phased_det_sg`). |
| `Sem/GroupSpec.lean`, `Sem/GroupAll.lean`, `Sem/GroupSafe.lean`, `Sem/GroupTable.lean`, `Access/AccessSets.lean` | Clean scheduler runs induce `Phases.Run` and schedule-independent final states (`loop_run`, `eval_sched_indep`, `loop_raceFree_all`, `loop_runL`, `safeB_iff`). |
| `Sem/GroupModelBridge.lean`, `Sem/ReplayPrefix.lean`, `Sem/AffineRun.lean` | Bridges from executable `Group.loop`/`Group.runGrid` to `SimdPhases` and `Grid.SeqRun` (`loopP_sched_indep_sg`, `sched_runGrid_det`); guided replay prefix (`replayWithPrefix_clean_det`); lossless affine slot/trace compression (`hasConflictWith_iff`). |
| `Check/Replay.lean`, `Check/AccessList.lean`, `Check/GpuAddr.lean`, `Check/PoisonBranch.lean`, `Check/Texture.lean` | Witness replay confirmation (`judge_confirmed`, `unknown_approx`, `unknownLoads_load`, `aliasLoc_view`, `memcpyStrictOps_overlap_err`, `judge*Confirmed`, `proveCycleReplay_confirmed`), trace-to-items equivalence (`items_loop`), raw GPU address resolution (`gaPtr_raw`), pure-step preservation (`step_pure`), and texel exactness (`texel_known`). |
| `Check/Race.lean`, `Check/Relaxed.lean`, `Check/SyncRace.lean` | Relaxed, scoped, and full fence+ordered-atomic happens-before race judges across all valid `rf` (`racy_unordered`, `judge_relaxed`, `judgeScoped_relaxed`, `syncHb_le_overHb`, `checkCutB_sound`, `judgeSync_sound`). |

### Evaluator semantics and taint monitor

| Module(s) | Headline theorems & guarantees |
|---|---|
| `Sem/Layout.lean`, `Sem/Mem.lean`, `Sem/Paged.lean`, `Sem/Sparse.lean`, `Sem/FastGep.lean` | Struct alignment (`struct_field_fits`), load-after-store & partial-pointer invalidation (`load_store_*`, `access_oob_iff`), sparse paged equivalence (`flat_store`), and fast GEP equivalence (`gep_eq`). |
| `Sem/Int.lean`, `Sem/IntVProof.lean`, `Sem/Eval.lean`, `Sem/Concrete.lean`, `Sem/GroupEval.lean` | Width 1-64 LLVM 14 `BitVec` integer & intrinsic parity (`add_eq`, `binop_eq`, `intrinsic_air`), parallel phi moves (`phi_swap`), step monotonicity (`run_mono`), and strict `memcpy` non-overlap (`memcpyChecked_overlap_err`). |
| `Sem/FloatProof*.lean`, `Sem/MathTab.lean`, `Sem/SpecUlp.lean` | Bit-exact IEEE-754 + Apple FTZ/bfloat softfloat (`add_eq`, `div_eq`, `sqrt_eq`, `binop_eq`), GPU math tables (`ops_tabled`), and certified rational ULP interval comparisons/truncation (`encloseRat_sound`, `fcmpIv_*_sound`, `fptoiIv_sound`). |
| `Sem/PackedFloat.lean`, `Sem/QuantFormat.lean`, `Sem/Texture.lean`, `Sem/Tensor.lean`, `Sem/TensorProof.lean` | macOS 27 FP4/FP8/UE8M0/FP6 formats (`fp4E2M1_roundtrip`, `fp8UE4M3_roundtrip`), buffer-backed texel exactness (`texel_exact`), and Metal 4 tensor/NAX/slice injectivity (`coopCoordNax_injective`, `slice_elemPtrAddr_bounds`). |
| `Taint/TaintNI.lean`, `Taint/TaintNIFull.lean`, `Sem/RulesDefs.lean`, `Sem/Rules.lean`, `Sem/Monitor*.lean` | Small-step CFG non-interference (`TaintNIFull.ni`), verdict rule definiteness (`tierOf_definite`), step outcome simulation (`mstep_o`), and scalar shadow refinement (`finding_definite_bits`). |
| `Sem/ShadowSound.lean`, `Sem/MemShadowSound*.lean`, `Sem/MemShadowOverlaySound.lean`, `Sem/FinderBridgeSound.lean`, `Sem/EvalModel.lean` | Vector/aggregate/flat/overlay/log shadow soundness (`selectSh_agree`, `storeSh_sound`, `materializeOverlay_spec`, `hzRec_log_replay_equiv`), may-write region coverage (`regionWrites_covers_targets`, `mrun_findings_sound`), and single-function concrete NI (`eval_ni_concrete`). |
| `Sem/FinderSound*.lean`, `Sem/RaceDet*.lean`, `Sem/EvalDriver.lean`, `Sem/MonitorDriver.lean` | Finder `fnext` and `runTg` loop invariants (`fnext_resOK`, `runTg_defOK`, `runTg_hz_mono`), `RaceDet` VC/benign bridge (`flushWW_benign_sound`), and parallel-TG sequential recheck contract (`recheckParVerdict_definite_agreed`). |

### Verdicts, seals, hardware profiles, recordings, hazards, and API

| Module(s) | Headline theorems & guarantees |
|---|---|
| `Verdict/HwProfiles.lean`, `Verdict/ProfileMonotone.lean`, `Verdict/Guards.lean`, `Verdict/Corollaries.lean` | Hardware profile monotonicity & `hwGate` (`profile_monotone`, `hwGate_untested_measured`, `hwGate_unmeasured`), tier/preview/assumption gating (`violation_apple`, `assumptionGate_violated_blocks_strong`), and end-to-end corollaries (`confirmed_or_definite_has_authorized_seal`). |
| `Verdict/Diffexec.lean`, `Verdict/StageA.lean`, `Verdict/StageD.lean`, `Verdict/AirFacts.lean`, `Verdict/Replays.lean`, `Verdict/Observed.lean`, `Verdict/FuzzGate.lean` | Stage A/D & 15 observed-path checklists (`validation_confirmed`, `found_confirmed`, `confirmed_all`, `rule_confirmed`) and AIR atomics-free scan (`nondet_atomics_free`). |
| `Verdict/Seal.lean`, `Verdict/Assumptions.lean`, `Verdict/StopReasons.lean`, `Verdict/Trust.lean`, `Verdict/BuildFail.lean`, `Verdict/KernelIdentity.lean`, `Verdict/Lint.lean`, `Verdict/OptGate.lean`, `Verdict/ReportLint.lean`, `Verdict/DiffCheck.lean` | Seal verification (`verifySeals_ok`, `verifySeals_empty_rejects`), 25 registered assumptions (`registry_count`), trust-record integrity (`forFinding_theorems_in_cited`), float-CAS/build-fail/kernel-identity rules, and `verify-opt`/report/diff gates (`decide_strict_accept_requires_proved`). |
| `Rec/DeciderCert.lean`, `Rec/Cert.lean`, `Rec/Sha256Proof.lean`, `Rec/Blobs.lean`, `Rec/Recording.lean`, `Rec/ReaderProof.lean` | Decider & v2 witness certificate provenance (`checkFuzzWithSeal_sound`, `metallibBitcodeRequiredOk_v2_sound`), FIPS 180-4 SHA-256 (`nist_*_block`), `.blobs` shuffle involutions (`unshuffle{4,2}_shuffle{4,2}`), path confinement (`safeRelPathPure_confined`), and overlay/record bounds (`overlay_isSome_iff_copyCovers`). |
| `Hazard/CmdOrder*.lean`, `Hazard/Hazard*.lean`, `Hazard/HeapAlias.lean`, `Hazard/Ivs.lean`, `Bounds/KernelExtent.lean` | Metal 3 & 4 command-ordering completeness & dual-rank reachability (`checker_complete`, `verdictFast_eq`, `dualRank_not_plus`), dispatch/host/unwritten/heap-alias rules (`race_definite`, `pairs_complete`, `walk_sound`, `aliasOverlap_exact_sound`), and interval algebra (`Ivs`). |
| `Api/ApiRules*.lean`, `Coverage/Proofs.lean`, `Coverage/Run.lean` | UAF, allocator-reset, concurrent-encoder, and residency API rules (`definite_sound`, `concurrent_sound`, `residency_complete`), and coverage accounting (`full_iff`, `accounted`, `below_complete`). |

### Numerics, fuzzing, NaN/precision, and 32-bit overflow

| Module(s) | Headline theorems & guarantees |
|---|---|
| `Bounds/ErrorBounds.lean`, `Bounds/FormatBounds.lean`, `Bounds/KernelBounds.lean`, `Bounds/FuzzSound.lean`, `Bounds/Chain.lean` | Order-independent sum, dot, block-FMA, norm, softmax, RMSNorm, LayerNorm, and SDPA error bounds (`tree_bound`, `truncBlockDotB_sound`, `sdpaChain_sound`). |
| `Fuzz/Num.lean`, `Fuzz/Bounds.lean`, `Fuzz/Flush.lean`, `Fuzz/Check.lean`, `Fuzz/ValueMove.lean`, `Fuzz/SpecialVal.lean`, `Fuzz/Series.lean`, `Fuzz/Special.lean`, `Fuzz/More.lean`, `Fuzz/OpsExt.lean` | Underflow/FTZ bounds (`dotU_sound`), series & inverse-monotone enclosures (`expEncl_sound`, `trEncl_sound`, `evalDagNodeRaw_alg_mem`), and fuzz element confirmation (`judge_num_sound`, `decideExact_confirmed_ne`). |
| `Nan/Ieee.lean`, `Nan/Birth.lean`, `Nan/ShadowRun.lean`, `Nan/Origin.lean`, `Nan/Precision.lean` | IEEE finite closure (`add_fin0`, `div_nan`), NaN birth impossibility (`birthExt_impossible`), shadow precursors (`isFtzZeroDivZero_subnormal_true`), origin selection (`origin_named`), and exact `Rat` bit-loss witnesses (`loses_iff`). |
| `Overflow/Check.lean`, `Overflow/Run.lean`, `Overflow/RunNI.lean`, `Overflow/DemandedGuard.lean`, `Overflow/AccumBounds.lean`, `Overflow/Lower*.lean`, `Overflow/ShiftAlignCheck.lean`, `Overflow/Inline.lean`, `Overflow/KnownBits.lean` | Interval & clean-register soundness (`inv_sound`, `clean_sound`), wrap reachability & untainted NI (`run_sound`, `definiteWrap_guarded_sound`), LLVM DemandedBits shrink/zext guards (`shrunkFits_sound_mod`), `i8`/`i16` accumulator bounds (`classifyAccum_safe_sound`), `KnownBits` transfers (`sound_*`), and lowering (`binInt_spec`, `gepWith_spec`). |

### Bit-vector validity and prove mode

| Module(s) | Headline theorems & guarantees |
|---|---|
| `Symb/Encode.lean`, `Symb/Simp.lean`, `Symb/Poly.lean`, `Symb/Solve.lean`, `Symb/DivFact.lean`, `Symb/KnownBits.lean` | LRAT CNF soundness (`holds_of_check`, `encodeChecked_some_holds`), word-level simplification, ring normal forms, `KnownBits`, and ceil-division fact injection (`holds_of_check_opt`, `holds_of_withDivFacts`). |
| `Symb/DiffBound.lean`, `Symb/WrappedInterval.lean`, `Symb/Congruence.lean`, `Symb/SolverOpts.lean`, `Symb/Narrow.lean`, `Symb/Enum.lean` | DBM negative-cycle unsatisfiability (`checkNegCycleB_unsat`), wrapped-interval & congruence domains, linear WP lowering (`lowerLinear_sound`), and bit-width narrowing (`narrow_*`). |
| `Symb/SymEvalProof.lean`, `Symb/SymEvalAux.lean`, `Symb/TabSound.lean` | Concrete Stage C fault soundness (`concrete_sound_of_check_opt`, `gepOK_concrete`, `privOK_concrete`) and `Tab.query` cone/builder soundness (`coneOKB_iff`, `tabQuery_implies_of_check_opt`). |
| `Prove/Rewrite.lean`, `Prove/DagSem.lean`, `Prove/PackedDecode.lean`, `Prove/FloatBounds.lean`, `Prove/FloatBVSem.lean`, `Prove/IntObl.lean`, `Prove/Prune.lean` | Term/DAG/packed-table/QF-BV float lowering (`FloatBV.*_val`, `tablesEq8_sound`), integer obligation soundness, and cone pruning (`prune_sound`). |
| `Prove/GroupLink.lean`, `Prove/PrivSem.lean`, `Prove/CodecSem.lean`, `Prove/SimdSem*.lean`, `Prove/ExecSem*.lean`, `Prove/RunSem*.lean`, `Prove/GroupSem.lean`, `Prove/Groups.lean`, `Prove/CrossRace.lean` | Single-step, sub-round, private/codec, SIMD/MMA collective, and multi-TG simulation (`step_sim`, `thread_sim`, `runGroup_sim`, `crossRaceCheck_disjoint`, `grid_det_of_runFp`). |
| `Prove/Sound.lean`, `Prove/SoundAux.lean`, `Prove/SoundExtra.lean`, `Prove/Equiv.lean`, `Prove/EquivSound.lean` | Total correctness & step-bounded termination under sequential, arbitrary-order, and concurrent grid schedules (`prove_sound_terminates_seq`, `prove_sound_terminates_order`, `prove_sound_terminates_grid`), plus two-kernel equivalence (`proveEquiv_sound_terminates`, `equiv_of_prefix_loopSummary_continuation`). |
| `Prove/UnitLifting.lean`, `Prove/SegmentCensus.lean`, `Prove/SweepDisjoint.lean`, `Prove/AtomicCell.lean`, `Prove/BenignWrite.lean`, `Prove/TensorBridge.lean`, `Prove/RedundantBarrier.lean`, `Prove/FastDivmod*.lean`, `Prove/Fold*.lean`, `Prove/AtomicSlotAxioms.lean` | Parametric footprint lifting & O(N log N) sweep disjointness (`unitDisjoint_implies_gridDet_of_runFp`, `allDisjointSweep_sound`), atomic reduction cells, benign writes, Metal 4 tensor bridge (`symMatmul2dTileChecked_exact_ok`), Granlund-Montgomery divmod, and redundant-barrier elimination. |
| `Prove/IdealReal.lean`, `Prove/RealBridge.lean`, `Prove/Roundoff*.lean`, `Prove/PrecisionGate.lean`, `Prove/FpCert.lean`, `Prove/LoopSummary.lean`, `Prove/RelSim*.lean`, `Prove/UniversalSafety.lean`, `Prove/VerifiedRewrites.lean` | Strictly separated `ideal_real` & dyadic `bounded_error` tiers (`expRatEquivB_sound`, `roundBf_exact_error_bound`, `checkFpErrorCert_sound`), `RelSim`/arbitrary-$N$ loop certificates (`checkParamNCert_sound`), universal safety (`checkUniversalSafetyB_sound`), and verified optimization rewrites (`checkRewriteCertB_sound`). |

### Wave 1-9 checkers and pure-Lean core engines

| Subsystem | Modules | Scope |
|---|---|---|
| Wave 1-3 (`wavecheck`) | `Verdict/{AbiLayout,FastMathElision,CompilerTriangulate,MslUbLint,PortabilityCheck,OptTraceGate,RepairHint}`, `Api/AllocMismatch`, `Symb/PartialTg`, `Check/PartialTgReduction`, `Prove/{ChainEquiv,OnlineSoftmax,BatchInv,FpExtract,DualAd}` | Host/device struct ABI, alloc extent/32-bit wrap, fast-math elision, compiler triangulation, MSL UB lints, partial-TG OOB/reduction, chip portability, anti-cheat trace gate, chain fusion, online softmax, batch invariance, FP extraction, dual-number AD. |
| Wave 4-6 (`wavecheck`) | `Nan/{CancelCert,FastMathDiv,BlameCert}`, `Verdict/{CrossFrameworkGate,TileMaskLint}`, `Sem/{QuantFormat,MeshState,QuadUniform,TexelRace}`, `Prove/{BlockPack,RepackRoundtrip}`, `Overflow/WidthGuard`, `Hazard/{Remanence,FrameRing,Mtl4Order,AccelOrder,RenderFeedback}`, `Api/{ArgBufCheck,HostLifecycle,FenceRules,IosurfaceCheck}` | Cancellation/variance/blame certificates, quantized block packing & repacking, heap remanence, frame-ring reuse, Metal 4 ML/allocator FSM, bindless argument buffers, host wait/purgeable lifecycle, mesh/quad-uniformity/texel races, raytracing BLAS/TLAS/IFT, render feedback, IOSurface NV12/P010. |
| Wave 7-9 (`wavecheck`) | `Overflow/BitRevKnownBits`, `Verdict/{SortCheck,AlgoOracle,FrontierLint,CpuRefGate,LitmusGate}`, `Check/{AllocRing,BarUniform}`, `Prove/{SpinDeadlock,ExecBudget,TgSliceAlias,DeterminismCert,GuardAudit,RobustnessCert,ScalarEvol,MultiDimBounds,SliceMap,RegionSlice}`, `Symb/{NonTerm,CubeTree,Concolic}`, `Sem/{CollContract,CovTrace}`, `Taint/ConstTimeCheck`, `Model/Litmus` | FFT bit-reverse bounds, sort/scan/histogram/compact oracles, GPU ring allocator, OBE spin-deadlock, execution budget, barrier uniformity, determinism certificates, WebGPU guard/robustness gates, constant-time non-interference, SCEV/multidim/slice framing, cube-and-conquer, concolic negation, hardware weak-memory litmus tests. |
| Core Engines (22 modules) | `Engine/{CacheKey,CliFormat,ConfigParse,FindingsCore,InitGen,MutateCore,Sampling,ShardMerge}`, `Hazard/TraceExtract`, `IR/CpuIrNorm`, `Rec/{Info,Redact,Validate}`, `Report/{AssumptionsDiff,Diagnostics,ExplainCore,Formats,Osv,PatchGen,PerfDiff}`, `Verdict/{AutoHarness,ClangAbiParse}` | Report formatting (SARIF/JUnit/HTML/OSV), shard merging, TOML config, TG sampling, recording validation/redaction, trace extraction, Clang ABI parsing, `--auto` harness synthesis, causal slicing, advisory patches, perf diffing (`reportcmd`/`enginecmd`/`reccmd`/`hazardextcmd`/`explainperfcmd`/`utilcmd`; 0 `sorry`, 0 `partial def`, 3 axioms only). |

## Stage B conditions, assumptions, and trust records

A Stage B run backs the concurrency theorems only when five conditions hold:

1. Race-check intervals span barrier to barrier.
2. Barriers fire only when all live threads wait at the same site; divergent collectives fall
   outside `SimdPhases` and intra-SIMD conflicts stay `SUSPECT`.
3. Two lanes of one SIMD group separated by a collective or `simdgroup_barrier` that both executed
   use `SimdPhases.PhaseRaceFree` (`phased_det_sg`); other intra-SIMD conflicts rely on A-SIMD
   and stay `SUSPECT`.
4. The schedule is a valid model execution (`XStep` or `Seq`) on a non-empty threadgroup.
5. Benign-race dismissal keeps per-byte last writes (`RaceDet.recMerge`), sees every writer of the
   interval, requires no atomic value returns, and restricts test-and-set to exact constant flag
   stores.

`Verdict/Assumptions.lean` registers 25 canonical assumption IDs attached to strong findings via
`details.trust`:

| ID | Assumption | Module / evidence |
|---|---|---|
| `A-MEM` | Race-free kernels run sequentially consistently | MSL 6.10.1 (no published Apple memory model) |
| `A-SIMD` | Lanes of one SIMD group execute in lock-step and reconverge at the IPDOM; divergent arms run in compiler-chosen order | `Model/Simd.lean`, [apple-gpu.md](apple-gpu.md) 1.2 |
| `A-CMD` | Metal orders GPU work only via modelled fences, events, tracked queue order, host sync, serial encoders (except same-call ICBs), and Metal 3/4 barriers | `Hazard/CmdOrder.lean`, [apple-gpu.md](apple-gpu.md) 6 |
| `A-OBS`, `A-REPORT`, `A-RETAIN`, `A-RES`, `A-ACCESS` | Host observes completion only via APIs/memory; Metal reports `Completed` in queue order; retained CBs keep buffers alive; residency selectors and AIR argument usage match model | `Api/ApiRules.lean` |
| `A-OBE` | Threadgroups launch in index order and resident TGs stay scheduled while others spin (`<= C` resident) | `Model/Progress.lean`, [apple-gpu.md](apple-gpu.md) 1.3 |
| `A-RLX` | Relaxed atomics give atomicity and per-location modification order without happens-before | `Check/Relaxed.lean`, MSL 6.16.1, [apple-gpu.md](apple-gpu.md) 2 |
| `A-REPLAY` | Replay runs the witness TG alone; dropped OOB stores taint loads (not registers), and faults after unreached dropped stores assume the store does not reorder earlier | `Check/Replay.lean` |
| `A-LLVM14` | AIR integer and CFG semantics match LLVM 14 `BitVec` semantics | `Sem/IntSpec.lean` |
| `A-APPLE-FLOAT`, `A-IEEE754` | Float arithmetic follows IEEE 754-2019 with Apple FTZ, tie-breaking, and canonical NaN rules | `Sem/FloatProofApple.lean`, [apple-gpu.md](apple-gpu.md) 4 |
| `A-MEASURED` | Hardware-measured rules and lookup tables hold on the active hardware profile | `Verdict/HwProfiles.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-LAUNCH-LIMITS` | Exceeding recorded per-TG thread or TG-memory limits drops or fails the launch as measured | `Hazard/HazardRules.lean` |
| `A-GRID-WRAP` | Grid axes `>= 2^32` threads wrap 32-bit threadgroup counts on Apple Metal drivers | `Verdict/Guards.lean` |
| `A-MERGED-LOAD` | Misaligned merged vector loads match the Stage D Apple GPU model | `Verdict/Diffexec.lean` |
| `A-GPU-VALIDATION` | Metal Shader Validation and API Validation accurately report GPU OOB and API misuse | `Verdict/StageA.lean` |
| `A-DETERMINISTIC-NO-ATOMICS` | Atomics-free kernels without OOB writes execute deterministically unless a data race occurs | `Verdict/StageA.lean` |
| `A-GPU-OBSERVATION` | GPU output buffers read back by the harness reflect actual kernel execution | `Verdict/Observed.lean` |
| `A-HOST-CONTRACT` | Caller-supplied host buffer sizes and extents match the recorded or declared symbolic contract | `Symb/Sizes.lean` |
| `A-IDEAL-REAL` | Opt-in `ideal_real` equivalence assumes exact rational/real arithmetic rather than IEEE rounding | `Prove/IdealReal.lean`, `Prove/RealBridge.lean` |
| `A-PROVE-DISJOINT-BUFS` | `airlean prove` treats distinct buffer arguments as disjoint unless `alias` is declared in the spec | `Prove/Spec.lean`, `Cmd/ProveCheck.lean` |
| `A-OPAQUE-POINTWISE` | Uninterpreted external/transcendental calls in `airlean prove` are pure functions of bit-level inputs | `Verdict/Assumptions.lean` |

`verdictcheck` (`Verdict/Trust.lean`) attaches per-finding `details.trust` records naming the
decider, cited theorems (`57` entries in `Verdict.Trust.citedTheorems`), and quad-state assumption
statuses (`triggered`, `not_applicable`, `unknown`, `violated`; any `violated` status caps strong
tiers at `SUSPECT`). `airlean verify` (`Rec/DeciderCert.lean`) re-verifies certificates for Stage
B, launch-limit, `fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, and `overflowcheck`.

### Runtime `*Defs` / `*Core` / `*Keys` support layout

Heavy proof files stay outside `AirleanBin` via runtime-only companion modules across subsystems:
`Bounds/FormatBoundsDefs`, `Check/{Machine,RelaxedDefs,SyncRaceDefs}`, `Fuzz/{BoundsDefs,FlushDefs}`,
`Hazard/{CmdOrderExactDefs,CmdOrderKeys,HazardPairsDefs}`, `IR/{LowerDefs,EvalDomainDefs,CoreExecDefs,Syntax,Lex,Print,Dump}`,
`Nan/{BirthDefs,OriginDefs}`, `Prove/{ExecSemAux,RunSemAux,FastDivmodDefs,FpCertDefs,IdealRealDefs,RealBridgeDefs,RedundantBarrierDefs,RelSimCheckDefs,RoundoffDefs,RoundoffExtDefs,UniversalSafetyDefs,VerifiedRewritesDefs}`,
and `Sem/{GroupTableDefs,MonitorCore,RulesDefs,Shadow,Value,WitTrace}`. Split proof files
(`ExecSemExt{Pure,Mem,Conv}`, `SimdSem{Base,Reduce,Mma}`, `MemShadowSound{Core,Calls,Coll}`)
parallelize `lake build` across cores without changing `airlean-bin`'s transitive closure.

## Not done

Findings resting on these items stay `SUSPECT` until closed:

- Monitor/finder gaps: interprocedural calls/frames and full-schedule replay correspondence for
  `Sem/RaceDet.lean` (flat/overlay `MemSh`, `FinderBridgeSound`, `FinderSound*`, `Tensor`,
  `RaceDetSound` VC/benign bridges, and single-function `EvalModel` are proved).
- Unchecked search outputs: per-launch Stage B summaries counted by `coveragecheck`, and
  `Nan/Run.lean` concrete values (`hazard-sem`, `race-relaxed-flag`, `race-texture`,
  `simdgroup-barrier-divergence`, `non-resident`, and `infinite-loop` are replayed by
  `airlean-check`).
- Approximate values: bit-exact non-tabled fp32 transcendentals (`SpecUlp` gives sound
  comparison/truncation intervals), coarse half/bfloat replay conversions, and fast fp32 division
  without `--rcp` on a verified FTZ profile.
- Metal 4 tensor ops: `tensor-op` (`matmul2d`, `convolution2d`, slices, element pointers) and
  `oob-tensor` graduated out of `--preview`; unmeasured cooperative/NAX layouts (e.g. M6) and
  non-exact type combinations stay `SUSPECT` or "not analysed".
- Sync races: `Check/SyncRace.lean` decides fence/ordered-atomic races on complete traces;
  stopped/parked TGs, tainted branches before fences, truncated sync traces, and non-`mem_device`
  `mem_flags` stay conservatively "cannot check".
- Stage C fallback: `Tab.query` translation, cones, and builder rules are proved in
  `Symb/TabSound.lean`; full symbolic path exploration in `Symb/Exec.lean` for fallback paths
  remains unproved (`int-overflow` uses `checkAir`).
- Missing recording data: unrecorded external function pointers or VFTs mutated before CB
  completion (`table-changed`).
- Scheduler/model links: `GroupSafe` accepts `AtomicOK` only on untouched bytes; measured `Grid`
  footprints and AIR-CFG-to-`Simd.Prog` correspondence are tested, not mechanized; full LLVM 14
  grammar roundtrips and filesystem/gzip/LZ4 decompression parity remain tested.

## Axioms

Verify zero forbidden constructs and standard-3-axiom purity locally:

```bash
python3 scripts/audit.py --forbidden lean
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean
```

- `scripts/audit.py --forbidden lean` scans all `546` `.lean` files (preserving `{...}` inside
  interpolated strings) and `lean/lakefile.toml` for `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`,
  `admit`, `admitGoal`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`,
  `skipKernelTC`, `axiom`/`axiomDecl`, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`,
  `bv_decide`, `csimp`, `implemented_by`, `extern`, `unsafe`, and `debug.*`. Under
  `lean/AIRLean/`, `0` `sorry`, `0` `partial def`, and `0` `register_simp_attr` are enforced.
- `lean/AxiomAudit.lean` verifies all `2,113` listed theorems and sweeps all `106,409` library
  constants in `AIRLean` against only `propext`, `Classical.choice`, and `Quot.sound`.
- `lean/StatementsAudit.lean` audits: (1) elaborated `Prop` contracts of `77` headline theorems
  (`AIRLEAN_DUMP_STATEMENT_CONTRACTS=1` emits JSON); (2) `1,752` `Cmd` constants (3 axioms only,
  no FFI/csimp/custom `implemented_by`); (3) all 6 Lean 4 codegen-hook `PersistentEnvExtension`s
  (`exportAttr.ext`, `regularInitAttr.ext`, `builtinInitAttr.ext`,
  `Compiler.LCNF.passManagerExt`, `Compiler.LCNF.Simp.ConstantFold.folderExt`,
  `Compiler.LCNF.postponedCompileDeclsExt`); and (4) one-way `TrustedClosure` across `43,138`
  core theorems (no dependency on `Cmd.*`, `AirleanBin`, or `IO`) plus all `57`
  `Verdict.Trust.citedTheorems`.
