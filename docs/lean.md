# Lean 4 proofs and deciders

AIRLean's pipeline (CLI, recording reader, AIR evaluator, Metal host coordination, inter-dispatch
hazards, Wave 1-9 checkers, reporting, and verdict gating) runs in compiled Lean 4 (`lean/`).
Every `CONFIRMED` or `DEFINITE` finding is decided by a compiled `airlean-bin` subcommand backed
by machine-checked theorems.

The theorems prove soundness for the Lean models in `lean/AIRLean/` (AIR integer/float/memory
semantics, scheduling, barriers, command ordering, verdict rules), not the entire tool. Links such
as `Group.loop_run`, `MonitorSound.mstep_o`, and `runTg_defOK` / `runTg_hz_mono` are proved;
`interpose.m`, `metal_host.m`, Metal drivers/silicon, full LLVM 14 parser parity, and concrete
`EvalDriver.runTg` parity stay in the trusted computing base (TCB) and are tested or measured. A
TCB defect can invalidate a verdict while every theorem holds.

## Build layout and proof separation

`lean/` is a Lean 4.34.1 Lake project with zero external dependencies (no Mathlib): `546` `.lean`
files (`187,142` lines) total, `504` files (`172,940` lines) under `lean/AIRLean/`.

```bash
airlean setup --lean                           # lake build: AIRLean proofs + airlean-bin
airlean doctor                                 # checks airlean-bin (22 subcommands) freshness
cd lean && lake build airlean-test             # 13 test/generator subcommands
cd lean && lake exe airlean-test native-suite  # 37 compiled native Lean suites (~0.24 s)
```

`lean/lakefile.toml` builds two multicall executables:

- `airlean-bin` (`defaultTargets`, `321` reachable files / `96,562` lines, `22` subcommands in
  `airlean.lean.PROD_SUBCMDS`): 8 verdict-sealing deciders (`verdictcheck`, `airlean-check`,
  `hazardcheck`, `apicheck`, `symbcheck`, `fuzzcheck`, `overflowcheck`, `leaneval --symb`, writing
  `AIRLEAN_SEAL_LOG` records verified by `verdictcheck`), 5 evaluator/prover/RPC subcommands
  (`coveragecheck`, `nancheck`, `monitorcheck`, `proveCheck`, `wavecheck` with `57` persistent
  JSON-RPC ops), 6 Core Engine subcommands (`reportcmd`, `enginecmd`, `reccmd`, `hazardextcmd`,
  `explainperfcmd`, `utilcmd`), and 3 native CLI/container subcommands (`metallibparse`,
  `nativecli`, `cli`).
- `airlean-test` (not shipped in wheels): `13` test/generator subcommands (`accesscheck`,
  `evaltest`, `memcheck`, `recread`, `intcheck`, `boundsgen`, `airparse`, `grouptest`,
  `floatcheck`, `shadowcheck`, `symbenum`, `drtest`, and `native-suite` with `37` suites compiled
  at `-O0`).

Shared IR and runtime/proof separation: `AIRLean/JsonUtil.lean` + `Cmd/JsonRpc.lean` share JSON
codecs and batch IPC; `IR/LowerDefs.lean` + `IR/Lower.lean`, `IR/EvalDomainDefs.lean` +
`IR/EvalDomain.lean`, and `IR/CoreExecDefs.lean` + `IR/CoreExec.lean` split executable IR
lowering, domain lifting, and BV execution from their proofs. Runtime `*Defs`/`*Core`/`*Keys`
companions keep proof-only modules (`FloatProof*`, `TaintNIFull`, `CmdOrderFastComplete`,
`RelSim`, `LoopSummary`) out of `AirleanBin`. All Metal/OS FFI stays outside Lean's TCB in
standalone Objective-C `lean/ffi/metal_host.m` over `IO.Process` JSON.

`airlean/lean.py` checks `.airlean` SHA-256 bundle stamps (Lean sources, `airlean-bin`,
`libleanshared.dylib`); wheels never invoke `lake`. `AxiomAudit.lean` verifies axiom hygiene
across all audited theorems (including small CLI/parser helper lemmas), while
`StatementsAudit.lean` checks the `77` core soundness/verdict headline theorems and `57`
`Trust.citedTheorems`. CI (`Lean proofs`) runs
`scripts/audit.py --forbidden lean`, `lake build`, `AxiomAudit.lean`, `StatementsAudit.lean`,
`leanchecker AIRLean`, `leanchecker Cmd`, `airlean-test native-suite`,
`scripts/lean_verify.py crosscheck` (`28` cases across 10 deciders), and
`scripts/lean_verify.py mutants --proof-only` (`8` mutants in CI; `67` locally).

## What Lean decides

No `CONFIRMED` or `DEFINITE` verdict has a Python fallback or bypass switch; `Verdict/Guards.lean`
caps unchecked findings at `SUSPECT`. Search stages (`Sem/Finder.lean`, `Symb/Search.lean`, prove
mode) only propose candidates. No analysis uses an SMT solver: SAT answers come from CaDiCaL with
LRAT proofs checked by Lean's verified `Std` checker, or models Lean evaluates directly.

| Verdict | Search | Decider | Proved | Measured / assumed | Tested only |
|---|---|---|---|---|---|
| Stage B faults (OOB, null/dead, div-0, `sdiv` overflow, `unreachable`, poison use) | `leaneval` | `airlean-check` + `monitorcheck` (9 kinds) | `MonitorSound.finding_definite_bits`, `ShadowSound`, `MemShadow*Sound`, `FinderBridgeSound`, `FinderSound*`, `Tensor`, `RaceDetSound`, `Replay.judge_confirmed` | `A-REPLAY`, `A-OBE`, `--math`/`--rcp`, fp32 FTZ | Calls/frames, full-schedule `RaceDet` replay, GPU parity, I/O |
| Stage B races, barrier div., misaligned, inactive-lane, stale tensor | `leaneval` | `airlean-check` (`Race`, `SyncRace`, `Replay`) | `racy_unordered`, `items_loop`, `exec_raceFree`, `judge_relaxed`, `judgeSync_sound`, `judgeRace_*` | `A-RLX`, `A-SIMD`, `A-REPLAY` | `everyText` parity, trace non-interference |
| Stage C `DEFINITE` (`--symbolic`) | `leaneval --symb` | `Symb.solve` + LRAT (`leaneval` / `symbcheck`) | `holds_of_check_opt`, `concrete_sound_of_check_opt`, `gepOK_concrete`, `privOK_concrete`, `TabSound` | Trust base only | Reader, AIR parser, `Search.lean` setup |
| Inter-dispatch hazards | `Hazard/` + `hazardextcmd` | `hazardcheck` | `CmdOrder.definite_sound`, `verdictFast_eq`, `pairs_complete`, `race_definite`, `conflict_definite`, `capTier_strong` | `A-CMD`, profile ordering rules | Supplied access sets and AIR facts |
| Metal API (UAF, concurrent, validation) | `RecReader.lean` | `apicheck` | `definite_sound`, `excluded_access`, `concurrent_sound`, `residency_complete` | `A-OBS`, `A-REPORT`, `A-RETAIN`, `A-RES`, `A-ACCESS` | AIR facts (`quiet`, `uses`) |
| Stage A/D `CONFIRMED`, gates, seals, lints | `Pipeline`, `MetalHost`, `leaneval`, `EngineCmd` | `verdictcheck` | `Guards`, `Diffexec`, `StageA`, `StageD`, `Seal`, `BuildFail`, `KernelIdentity`, `Lint`, `Observed` (`15` paths) | GPU observations, `HwProfiles`, `2^32` wrap | JSON/wire codecs, producer honesty |
| Fuzz value `CONFIRMED` | `AIRLean/Fuzz/` | `fuzzcheck` + `verdictcheck` | `judge_num_sound`, `Bounds`, `Flush.dotU_sound`, `FuzzGate.rule_confirmed` | Library ULPs, flush slack, exp model | Winograd tile; addmm/masked/quant underflow |
| 32-bit index overflow `DEFINITE` | Interval + `Overflow/Search` (LRAT) | `overflowcheck` | `inv_sound`, `clean_sound`, `run_sound`, `definite_sound`, `LowerProof`, `DemandedGuard` | Trust base only | AIR parser, lowering, interval heuristic |
| NaN origin & precision (leads / `SUSPECT`) | `AIRLean/Nan/` + `leaneval` | `nancheck` | `origin_named`, `birth_impossible`, `site_reported` | Trust base only | Snapshot counts, `Nan/Run.lean` values |
| Coverage & `--require-coverage` | `Pipeline` (`Coverage/`) | `coveragecheck` | `full_iff`, `accounted`, `below_complete`, `appleReplayed_replayed` | Trust base only | Per-launch Stage B summary |
| `airlean prove`: `PROVED` | `proveCheck` | `proveCheck` | `prove_sound_terminates_*`, `proveEquiv_sound*`, `checkUniversalSafetyB_sound`, `checkFpErrorCert_sound` | Trust base + spec assumptions | AIR parser, spec elaboration |
| Wave 1-9 audits, gates, litmus | `NativeCli`, `NativeChecks` | `wavecheck` (`57` RPCs) | Per-module theorems in [Theorem inventory](#theorem-inventory) | `HwProfiles`, litmus histograms, `--cpu-ref`, traces | `Cmd/WaveCheck.lean` codecs, recorder, GPU host |

### SUSPECT by design

These findings stay `SUSPECT` because neither Metal nor the hardware guarantees a stronger claim
([analyses.md](analyses.md)):

| Class | Lean rule |
|---|---|
| Apple `/System/` code (MPS, MPSGraph) | `cap_apple` and `Guards.violation_apple` block all strong verdicts |
| Approximate op in address, branch, or divisor | Replay yields poison (`unknown_approx`, `approxOps_udiv`, `approxOps_denormal`); `--math`, FTZ `--rcp`, and `SpecUlp` restore exactness |
| Fault after a dropped OOB store | `A-REPLAY` drops the store and marks loads unknown (`unknownLoads_load`); earlier faults still confirm |
| Spin-wait released only by a later TG | `Progress.obe_hang`: replay returns "cannot check" |
| Schedule-dependent values & benign races | Atomic RMW returns tainted (`rmw_old_values_differ`); identical-byte writes benign (`BenignRaces.flush_sound`); intra-SIMD excluded (`A-SIMD`) |
| Data-only overflow, `garbage * exact 0`, inactive-lane fill | `Rules.badUseTier` keeps stored-data overflow `SUSPECT`; `mulSh` taints `garbage * 0` |
| Texture faults, non-buffer texels, `precision-loss`, GPU-only `DEFINITE` | OOB textures are defined (MSL 2.2); non-buffer texels stay unknown (`texel_known`); `nancheck` emits leads; GPU caps at `CONFIRMED` |

Temporarily `SUSPECT` until closed in [Not done](#not-done):

| Class | Why it stays `SUSPECT` |
|---|---|
| Fast fp32 division without `--rcp` | `airlean-check` keeps the quotient unknown unless `--rcp` runs on a verified FTZ profile (`FastDiv.fdiv`) |
| Sync races on incomplete traces | `Check/SyncRace.lean` requires clean completion and untruncated traces; stopped/parked TGs, tainted pre-fence branches, and non-`mem_device` flags stay `SUSPECT` |
| Unmeasured `simdgroup_matrix` products | Replay and monitor treat value-dependent products without `--math` as unknown (`mmaUnknown`, `unknownSh`) |
| Replays past resource limits | Caps (`--max-bytes` 256 MiB, `--max-steps` 2M, `--max-moves` `2^28`, `--max-trace` `2^20`, `--max-releases` `1,024`, depth `256`) return "cannot check" |

Tool failures never degrade to `SUSPECT`: missing/stale binaries, decider crashes/timeouts, or
search-vs-decider disagreements (`airlean.lean.disagree`; pytest raises `airlean.lean.Mismatch`)
exit `4` ([usage.md](usage.md#exit-codes)).

## Trust base

Trusting a `CONFIRMED` or `DEFINITE` verdict requires trusting the items in the right column (not
search heuristics or CaDiCaL, whose wrong answers are rejected or exit `4`):

| Layer | Proved in Lean | Trusted / tested |
|---|---|---|
| Kernel & runtime | `AxiomAudit.lean` (`2,113` theorems, `106,409` constants), `StatementsAudit.lean` (`77` headlines, `1,752` `Cmd` constants), `leanchecker` | Lean 4 kernel, 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`), Lean compiler & `libleanshared.dylib` (`0` `extern`/`unsafe`/`implemented_by`) |
| AIR extraction | `Rec/Metallib.lean` `MTLB` slice bounds + SHA-256 manifest & `bitcode_sha256` verification | Apple `metal` compiler and `metal-opt -S` disassembler (runtime MSL trusts `metal`) |
| Capture & GPU host | `Rec/{ReaderProof,Sha256Proof,Blobs,DeciderCert,Cert}` (path confinement, `.blobs` headers/shuffles, overlay bounds, SHA-256, certs) | `airlean/interpose.m`, standalone `lean/ffi/metal_host.m` (outside Lean TCB), macOS/Metal driver & silicon, filesystem/gzip/LZ4 I/O |
| Parser & evaluator | `IR/ParseProof.lean` (lexer fuel/determinism, `CanonTy`, `parseModule` WF), `MonitorSound`, `FinderSound*`, `recheckParVerdict_definite_agreed` (parallel TG `tg_threads > 1` re-runs sequentially on any finding/stop, exit `4` on mismatch) | Full LLVM 14 grammar parity, concrete `EvalDriver.runTg` parity against GPU (`native-suite`, `test_airlean.py`, `crosscheck`), inter-stage facts |
| Hardware models | Model theorems in `lean/AIRLean/` + `Verdict/HwProfiles.lean` monotonicity | Empirical chip rules in [apple-gpu.md](apple-gpu.md) and `lean/profiles/*.json` |

## Theorem inventory

Every constant in `AIRLean` (`2,113` listed theorems, `106,409` constants) uses only the 3
standard axioms; `StatementsAudit.lean` checks `77` headline `Prop` contracts, `57`
`Trust.citedTheorems`, `43,138` core theorems (`TrustedClosure`), and `1,752` `Cmd` constants.
Guard lemmas in `Verdict/Guards.lean` and `Verdict/Observed.lean` prove checklist properties rather
than physical hardware sufficiency.

| Family | Key modules | Headline theorems & guarantees |
|---|---|---|
| Shared IR, lowering, parser & bitcode | `IR/{Lower*,EvalDomain*,CoreExec*,ParseProof,WF,Kernel,Devirt,CFG,Metallib,Bitcode*,Reduce,WTO,CpuIrNorm}` | Canonical lowering & domain/BV lifting (`canonICmp_concrete_eq`, `liftVec*M_rel`, `intBinCore_sound`), lexer/WF (`tokenize_fuel_sufficient`, `parseModule_blocks_terminated`), total `MTLB`/bitcode lifting (`parseMetallib_slices_in_bounds`, `liftBitcode_failClosed_unknownOp`), slicing & WTO (`backwardSlice_preserves_target`, `checkLoopInvCertB_sound`). |
| Concurrency, scheduling & replay | `Model/{Epoch*,Phases*,Atomics,BenignRaces,Barriers,Grid,Progress,Simd*}`, `Sem/{Group*,ReplayPrefix,AffineRun}`, `Check/{Replay,AccessList,GpuAddr,PoisonBranch,Texture,Race,Relaxed,SyncRace}` | Schedule independence (`final_unique`, `phased_seq_det`, `atomic_final_unique`, `flush_sound`, `grid_phased_det`, `phased_det_sg`), barrier/OBE progress (`barrier_progress`, `obe_terminates`), executable bridges (`loop_run`, `loopP_sched_indep_sg`, `sched_runGrid_det`), witness & sync-race replay (`judge_confirmed`, `judge_relaxed`, `judgeSync_sound`). |
| Evaluator semantics & taint monitor | `Sem/{Layout,Mem,Paged,Sparse,FastGep,Int*,Eval,Concrete,FloatProof*,MathTab,SpecUlp,PackedFloat,QuantFormat,Texture,Tensor*,Rules*,Monitor*,ShadowSound,MemShadow*,Finder*,RaceDet*}`, `Taint/TaintNI*` | Memory/GEP/BitVec/IEEE+FTZ/FP4/FP8/tensor parity (`load_store_*`, `add_eq`, `encloseRat_sound`, `fp4E2M1_roundtrip`, `coopCoordNax_injective`), CFG non-interference (`TaintNIFull.ni`), shadow/overlay/finder soundness (`mstep_o`, `finding_definite_bits`, `storeSh_sound`, `runTg_defOK`, `flushWW_benign_sound`, `recheckParVerdict_definite_agreed`). |
| Verdicts, seals, profiles, recordings, hazards & API | `Verdict/{HwProfiles,ProfileMonotone,Guards,Corollaries,Diffexec,StageA,StageD,Seal,Assumptions,Trust,Observed,FuzzGate,OptGate,Lint,BuildFail,KernelIdentity}`, `Rec/{DeciderCert,Cert,Sha256Proof,Blobs,ReaderProof}`, `Hazard/{CmdOrder*,Hazard*,HeapAlias,Ivs}`, `Api/ApiRules*`, `Coverage/*` | Profile/tier/seal gating (`profile_monotone`, `violation_apple`, `verifySeals_ok`, `confirmed_or_definite_has_authorized_seal`), FIPS 180-4 SHA-256 & `.blobs` involutions, Metal 3/4 command-order completeness (`checker_complete`, `verdictFast_eq`, `race_definite`), API lifecycle (`definite_sound`, `residency_complete`), coverage (`full_iff`, `accounted`). |
| Numerics, fuzzing, NaN & 32-bit overflow | `Bounds/{ErrorBounds,FormatBounds,KernelBounds,FuzzSound,Chain}`, `Fuzz/{Num,Bounds,Flush,Check,Series,Special*}`, `Nan/{Ieee,Birth,ShadowRun,Origin,Precision}`, `Overflow/{Check,Run*,DemandedGuard,AccumBounds,Lower*,KnownBits}` | Order-independent sum/dot/SDPA bounds (`tree_bound`, `sdpaChain_sound`), FTZ/series fuzz confirmation (`dotU_sound`, `judge_num_sound`), NaN birth/origin/bit-loss (`birthExt_impossible`, `origin_named`, `loses_iff`), interval/DemandedBits/accum wrap soundness (`inv_sound`, `run_sound`, `shrunkFits_sound_mod`). |
| BV validity & prove mode | `Symb/{Encode,Simp,Poly,Solve,DivFact,DiffBound,WrappedInterval,Congruence,Narrow,SymEvalProof,TabSound}`, `Prove/{Rewrite,DagSem,FloatBV*,Group*,ExecSem*,RunSem*,Sound*,Equiv*,UnitLifting,SweepDisjoint,AtomicCell,TensorBridge,IdealReal,RealBridge,Roundoff*,FpCert,LoopSummary,RelSim*,UniversalSafety,VerifiedRewrites}` | LRAT CNF & Stage C soundness (`holds_of_check_opt`, `concrete_sound_of_check_opt`, `tabQuery_implies_of_check_opt`), total correctness & termination (`prove_sound_terminates_{seq,order,grid}`), two-kernel equivalence (`proveEquiv_sound_terminates`), sweep disjointness, `ideal_real` & `bounded_error` tiers (`checkFpErrorCert_sound`), `RelSim`, universal safety, verified rewrites. |
| Wave 1-9 checkers & 22 Core Engines | `wavecheck` (Waves 1-9 across `Verdict/`, `Api/`, `Symb/`, `Check/`, `Prove/`, `Nan/`, `Sem/`, `Overflow/`, `Hazard/`, `Taint/`, `Model/Litmus`) + 22 modules in `Engine/`, `Rec/`, `Report/`, `Hazard/TraceExtract`, `IR/CpuIrNorm`, `Verdict/{AutoHarness,ClangAbiParse}` | Struct ABI, alloc extent, fast-math elision, triangulation, partial-TG, portability, chain/softmax/batch-inv/AD, cancel/blame certs, block pack, heap remanence, frame ring, Metal 4 ML/FSM, bindless argbuf, mesh/quad/texel/RT/render/IOSurface, FFT/sort/scan/ring/OBE/budget/bar-uniform/det/WebGPU/const-time/SCEV/concolic/litmus, plus SARIF/JUnit/HTML/OSV/config/sampling/validation (`0` `sorry`, `0` `partial def`). |

Runtime `*Defs`/`*Core`/`*Keys` companions (`Bounds/FormatBoundsDefs`, `Check/{Machine,RelaxedDefs,SyncRaceDefs}`, `Fuzz/{BoundsDefs,FlushDefs}`, `Hazard/{CmdOrderExactDefs,CmdOrderKeys,HazardPairsDefs}`, `IR/{LowerDefs,EvalDomainDefs,CoreExecDefs}`, `Nan/{BirthDefs,OriginDefs}`, `Prove/{ExecSemAux,RunSemAux,*Defs}`, `Sem/{GroupTableDefs,MonitorCore,RulesDefs,Shadow,Value,WitTrace}`) and split proof files (`ExecSemExt*`, `SimdSem*`, `MemShadowSound*`) keep `AirleanBin` compact and parallelize `lake build`.

## Stage B conditions and canonical assumptions

Stage B runs back the concurrency theorems only when: (1) intervals span barrier to barrier; (2)
barriers fire only when all live threads wait at one site (divergent collectives stay `SUSPECT`);
(3) intra-SIMD pairs separated by a shared collective/`simdgroup_barrier` use `SimdPhases`
(`phased_det_sg`), while other intra-SIMD pairs rely on `A-SIMD` and stay `SUSPECT`; (4) execution
is a valid `XStep`/`Seq` run on a non-empty TG; and (5) benign-race dismissal keeps per-byte last
writes (`RaceDet.recMerge`), sees all writers, excludes atomic return values, and restricts
test-and-set to exact constant flag stores.

`Verdict/Assumptions.lean` registers 25 canonical assumption IDs attached to strong findings via
`details.trust` (`Verdict/Trust.lean`, `57` cited theorems; any `violated` quad-state status caps
strong tiers at `SUSPECT`). `airlean verify` (`Rec/DeciderCert.lean`) re-verifies certificates for
Stage B, launch-limit, `fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, and `overflowcheck`.

| ID | Assumption | Module / evidence |
|---|---|---|
| `A-MEM` | Race-free kernels run sequentially consistently | MSL 6.10.1 |
| `A-SIMD` | SIMD lanes run lock-step and reconverge at IPDOM; divergent arms run in compiler-chosen order | `Model/Simd.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-CMD` | Metal orders GPU work only via modelled fences, events, tracked queues, host sync, serial encoders (except same-call ICBs), and Metal 3/4 barriers | `Hazard/CmdOrder.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-OBS` | Host observes completion only via modelled APIs and memory | `Api/ApiRules.lean` |
| `A-REPORT` | Metal reports `Completed` status in queue order | `Api/ApiRules.lean` |
| `A-RETAIN` | Retained command buffers keep referenced buffers alive | `Api/ApiRules.lean` |
| `A-RES` | Residency selectors match the modelled residency graph | `Api/ApiRules.lean` |
| `A-ACCESS` | AIR argument usage matches actual buffer access | `Api/ApiRules.lean` |
| `A-OBE` | Threadgroups launch in index order; resident TGs stay scheduled while others spin (`<= C`) | `Model/Progress.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-RLX` | Relaxed atomics give atomicity and per-location modification order without happens-before | `Check/Relaxed.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-REPLAY` | Replay runs the witness TG alone; dropped OOB stores taint loads and do not reorder earlier | `Check/Replay.lean` |
| `A-LLVM14` | AIR integer and CFG semantics match LLVM 14 `BitVec` semantics | `Sem/IntSpec.lean` |
| `A-APPLE-FLOAT` | Float ops follow Apple FTZ, tie-breaking, and canonical NaN rules | `Sem/FloatProofApple.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-IEEE754` | Safe-mode float arithmetic follows IEEE 754-2019 | `Sem/FloatProof*.lean` |
| `A-MEASURED` | Hardware-measured rules and math tables hold on the active profile | `Verdict/HwProfiles.lean`, [apple-gpu.md](apple-gpu.md) |
| `A-LAUNCH-LIMITS` | Exceeding recorded TG thread or TG-memory limits drops/fails the launch as measured | `Hazard/HazardRules.lean` |
| `A-GRID-WRAP` | Grid axes `>= 2^32` threads wrap 32-bit threadgroup counts on Metal drivers | `Verdict/Guards.lean` |
| `A-MERGED-LOAD` | Misaligned merged vector loads match the Stage D Apple GPU model | `Verdict/Diffexec.lean` |
| `A-GPU-VALIDATION` | Metal Shader Validation and API Validation accurately report GPU OOB and API misuse | `Verdict/StageA.lean` |
| `A-DETERMINISTIC-NO-ATOMICS` | Atomics-free kernels without OOB writes are deterministic unless racy | `Verdict/StageA.lean` |
| `A-GPU-OBSERVATION` | GPU output buffers read back by the harness reflect actual kernel execution | `Verdict/Observed.lean` |
| `A-HOST-CONTRACT` | Caller-supplied buffer sizes/extents match the recorded or symbolic contract | `Symb/Sizes.lean` |
| `A-IDEAL-REAL` | Opt-in `ideal_real` equivalence assumes exact rational/real math instead of IEEE rounding | `Prove/IdealReal.lean`, `Prove/RealBridge.lean` |
| `A-PROVE-DISJOINT-BUFS` | `airlean prove` treats distinct buffer args as disjoint unless `alias` is declared | `Prove/Spec.lean`, `Cmd/ProveCheck.lean` |
| `A-OPAQUE-POINTWISE` | Uninterpreted external/transcendental calls in `airlean prove` are pure bit-level functions | `Verdict/Assumptions.lean` |

## Not done

Findings depending on these stay `SUSPECT` or "not analysed":

- Monitor/finder interprocedural calls/frames and full-schedule `Sem/RaceDet.lean` replay correspondence.
- Unchecked `coveragecheck` per-launch summaries and `Nan/Run.lean` concrete values.
- Non-tabled bit-exact fp32 transcendentals, coarse half/bfloat replay conversions, and fast fp32 division without `--rcp`.
- Unmeasured Metal 4 cooperative/NAX tensor layouts (e.g. M6) and non-exact type combinations.
- Sync races on stopped/parked TGs, tainted pre-fence branches, truncated traces, or non-`mem_device` `mem_flags`.
- Unproved Stage C fallback symbolic paths in `Symb/Exec.lean`, unrecorded function pointers, and post-encode mutated VFTs (`table-changed`).
- `GroupSafe` `AtomicOK` on touched bytes, mechanized `Grid` footprint / AIR-CFG-to-`Simd.Prog` bridges, full LLVM 14 grammar roundtrips, and I/O decompression parity.

## Axioms

```bash
python3 scripts/audit.py --forbidden lean
cd lean && lake build && lake env lean AxiomAudit.lean && lake env lean StatementsAudit.lean
```

- `scripts/audit.py --forbidden lean` scans all `546` `.lean` files and `lean/lakefile.toml` for
  `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`,
  `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `skipKernelTC`, `axiom`/`axiomDecl`, `addDecl`,
  `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`, `implemented_by`, `extern`,
  `unsafe`, and `debug.*`. Under `lean/AIRLean/`, `0` `sorry`, `0` `partial def`, and `0`
  `register_simp_attr` are enforced.
- `lean/AxiomAudit.lean` verifies `2,113` listed theorems and all `106,409` constants in `AIRLean`
  against only `propext`, `Classical.choice`, and `Quot.sound`.
- `lean/StatementsAudit.lean` audits `77` headline `Prop` contracts (`AIRLEAN_DUMP_STATEMENT_CONTRACTS=1`
  dumps JSON), `1,752` `Cmd` constants (3 axioms only), all 6 Lean 4 codegen-hook
  `PersistentEnvExtension`s (`exportAttr.ext`, `regularInitAttr.ext`, `builtinInitAttr.ext`,
  `Compiler.LCNF.passManagerExt`, `Compiler.LCNF.Simp.ConstantFold.folderExt`,
  `Compiler.LCNF.postponedCompileDeclsExt`), `TrustedClosure` across `43,138` core theorems (no
  dependency on `Cmd.*`, `AirleanBin`, or `IO`), and all `57` `Verdict.Trust.citedTheorems`.
