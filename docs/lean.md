# Lean 4 proofs and deciders

AIRLean's Python code searches for bugs: it records programs, runs the recorded launches,
fuzzes and gathers GPU observations. Every CONFIRMED or DEFINITE finding is then decided by an
executable written in Lean 4, in `lean/`, and the rules those executables apply come with
theorems. This page is for readers who want to know what a CONFIRMED or DEFINITE finding rests
on. It says:

- which Lean executable decides each kind of finding ("What Lean decides");
- what you have to trust, and what is proved, assumed, measured or only tested ("Trust base");
- the theorems, by area ("Theorems");
- what is not done ("Not done") and how to check the proofs yourself ("Axioms").

The sections after "Axioms" are reference material, one per Lean component.

**The theorems are about Lean models, not about the whole tool.** They hold for the definitions in
`lean/AIRLean/`: models of AIR's integer, float and memory semantics, of a threadgroup's
interleavings and barriers, of Metal's command ordering, and so on. Some links from a model to the
code that runs are proved (the Lean replay scheduler for clean runs, `GroupSpec.loop_run`; the
monitor's step, `MonitorSound.mstep_o`; and Stage B's threadgroup loop invariants `runTg_defOK` /
`runTg_hz_mono` in `FinderSound.lean`, while Stage B's `EvalDriver.runTg` concrete execution is
differential/parity-tested against the scheduler and the GPU). The others, listed under "Trust
base", are tested or measured, not proved: reading the recording, parsing the AIR, what the
hardware does. A bug in one of them can make a verdict wrong while every theorem stays true.

Contents:
- Overview: [Building](#building), [What Lean decides](#what-lean-decides), [Trust base](#trust-base), [Theorems](#theorems), [Conditions the stage B run must meet](#conditions-the-stage-b-run-must-meet), [Assumptions and gaps](#assumptions-and-gaps), [Not done](#not-done), [Axioms](#axioms)
- Concurrency models: [Barrier intervals and collectives](#barrier-intervals-and-collectives-epochlean-epochseqlean-phaseslean), [Atomics](#atomics-and-benign-writewrite-overlaps-atomicslean), [Benign races](#benign-races-benignraceslean), [Barrier progress and divergence](#barrier-progress-and-barrier-divergence-barrierslean), [Grid level](#grid-level-gridlean), [SIMD-group lock-step](#simd-group-lock-step-simdlean-simdorderlean-simdphaseslean), [Occupancy-bound execution](#occupancy-bound-execution-progresslean)
- The Lean evaluator: [Single-thread evaluator](#single-thread-evaluator-semevallean-semopslean-semeventslean), [Integers](#integers-semintspeclean-semintlean-intchecklean), [Floats](#floats-semfloatspeclean-semfloatlean-semfloatprooflean-floatchecklean), [Layout and memory](#layout-and-memory-semlayoutlean-semmemlean-memchecklean), [AIR parser](#air-parser-irlexlean-irparselean-irdumplean-irprintlean), [Threadgroup scheduler](#threadgroup-scheduler-semgrouplean-semcombinelean-semgroupspeclean-semgroupevallean), [Access-set check](#executable-access-set-check-accesssetslean-accesschecklean), [Differential tests](#differential-tests-of-the-lean-evaluator), [Concrete evaluator](#concrete-evaluator-semconcretelean-semevaldriverlean-leanevallean)
- Taint and the stage B finder: [Taint noninterference](#taint-noninterference-taintnilean), [Taint monitor on the full instruction set](#taint-monitor-on-the-full-instruction-set-taintnifulllean-ircfglean-semshadowlean-semruleslean), [Taint monitor in the evaluator](#taint-monitor-in-the-evaluator-semmonitorlean-semmonitordriverlean-monitorchecklean), [Soundness of the monitor's DEFINITE](#soundness-of-the-monitors-definite-semmonitorsoundlean), [The evaluator as a stage B finder](#the-evaluator-as-a-stage-b-finder-semfinderlean-semevaldriverlean-leanevallean), [Soundness of the finder](#soundness-of-the-finder-semfindersoundlean-semfindersoundfnextlean-semfindersoundshlean), [Stage D's reference run](#stage-ds-reference-run-semdiffexeclean-semevaldriverlean-leanevallean), [The witness trace](#the-witness-trace-of-airlean-explain-semwittracelean-semevaldriverlean-leanevallean)
- Witness certificates and replay: [Recording reader and witness certificates](#recording-reader-and-witness-certificates-rec), [Witness replay](#witness-replay-checklean)
- Verdict rules: [Verdict rules](#verdict-rules-verdictlean-verdictchecklean), [Float-CAS lint](#float-cas-lint-verdictlintlean-verdictcheck-lint), [Barrier-uniformity lint](#barrier-uniformity-lint-verdictbarrierlintlean-verdictcheck-barrier-leads), [Advisory patches](#advisory-patches-verdictpatchacceptlean-verdictcheck-patch-accept), [Identity-sentinel lint](#identity-sentinel-lint-verdictsentinellintlean-verdictcheck-sentinel-leads), [Custom / JIT kernel identity](#custom--jit-kernel-identity-verdictkernelidentitylean-verdictcheck-kernel-identity), [CONFIRMED from GPU observations](#confirmed-from-gpu-observations-verdictobservedlean-verdictcheck-observed), [Grid-axis wrap](#grid-axis-wrap-verdictguardslean-launchrule), [Candidates and selection](#candidates-and-selection-verdictselectlean-verdictcheck)
- Inter-dispatch ordering and the Metal API: [Inter-dispatch ordering](#inter-dispatch-ordering-cmdorderlean), [Inter-dispatch rules](#inter-dispatch-rules-cmdorderfastlean-hazardruleslean), [Candidate pairs](#candidate-pairs-enumerated-in-lean-cmdorderexactlean-hazardpairslean), [Metal API rules](#metal-api-rules-apiruleslean-apiruleschecklean)
- Numerics: [Error bounds](#error-bounds-errorboundslean-formatboundslean-kernelboundslean), [Generated fuzz bounds](#generated-fuzz-bounds-boundsfuzzlean-boundsfuzzsoundlean), [Fuzz CONFIRMED](#fuzz-confirmed-decided-by-lean-fuzzlean-fuzzchecklean), [NaN origin and precision rules](#nan-origin-and-precision-rules-nanlean-nanchecklean), [32-bit index overflow](#32-bit-index-overflow-overflowlean-overflowchecklean)
- Symbolic checks: [Bit-vector validity with a checked proof](#bit-vector-validity-with-a-checked-proof-symb-symbchecklean), [Prove mode](#prove-mode-provelean-provechecklean)
- Accounting and lifecycle: [Coverage claims](#coverage-claims-coverageruleslean-coverageproofslean-coveragechecklean), [Retiring Python reference engines](#retiring-python-reference-engines)

## Building

```bash
airlean setup --lean   # lake build in lean/: the proofs and every executable a run uses
airlean doctor         # whether each of them is built and current
cd lean && lake build NAME   # one test-only executable or the generator
```

`lean/` is a Lake project on Lean 4.34.1 (~168k lines across ~240 files; a cold `lake build`
takes several minutes on Apple Silicon and uses ~2.6 GB in `lean/.lake`) with no dependency beyond
Lean core (no Mathlib).
[lean/README.md](../lean/README.md) lists all 23 `lean_exe` targets:

- **12 runtime deciders** (`airlean.leanexe.EXES`, the lakefile's `defaultTargets`, built by
  `airlean setup --lean` and `lake build`):
  - **8 verdict-sealing executables** (write `AIRLEAN_SEAL_LOG` records verified by
    `verdictcheck`): `verdictcheck`, `coveragecheck`, `hazardcheck`, `nancheck`, `apicheck`,
    `symbcheck`, `fuzzcheck`, and `airlean-check`;
  - **4 evaluator / prover / checker deciders** (re-checked via `airlean-check` / `verdictcheck`
    or standalone prove/overflow CLI): `leaneval`, `monitorcheck`, `overflowcheck`, and
    `proveCheck`.
- **11 test-only / code-generation executables** (outside `EXES` and `defaultTargets`, not
  shipped in wheels): `accesscheck`, `evaltest`, `memcheck`, `recread`, `intcheck`, `boundsgen`,
  `airparse`, `grouptest`, `floatcheck`, `shadowcheck`, and `symbenum`.

To reproduce the axiom audit counts directly on any checkout, run
`cd lean && lake env lean AxiomAudit.lean` (audits both the representative listed theorems and
every constant in the compiled `AIRLean` library). Note that guard-level lemmas in
`Verdict/Guards.lean` (such as `violation_rule`, `diffexec_pass`, and `gpu_validation_pass`) are
rule-restatement theorems proving properties of the Lean guard predicates themselves rather than
end-to-end hardware soundness.

`airlean/leanexe.py`
locates each executable and checks that it is current (`leanexe.require`); most callers run it
through `leanexe.run`, while `verify.py`, `leanstageb.py` and `prove.py` start
their own process. An executable is current when `lake build --no-build` says so (lake's content
hashes of every module it imports). Each executable runs as one process per run and answers
request after request.

An installed AIRLean (no checkout) runs the executables its macOS arm64 wheel carries
(`scripts/build_wheel.py`), and only when the SHA-256 hashes of the Lean sources shipped next to
them, of each executable, and of `libleanshared.dylib` match what was recorded at the build;
it never runs lake.

`.github/workflows/lean.yml` scans the sources for forbidden constructs, builds the project,
checks exported proofs with `leanchecker`, runs `scripts/lean_interp_crosscheck.py`, runs
`scripts/lean_mutants.py`, and runs the axiom audit ("Axioms") on every push/PR touching `lean/`
as well as on a weekly Sunday schedule (`cron: "0 4 * * 0"`). The test suite builds the production
executables once per session (`tests/conftest.py`); each has its tests in
`tests/test_lean_*.py`.

## What Lean decides

Python searches; Lean decides. Every CONFIRMED or DEFINITE finding needs a Lean decider: there
is no Python form of the rules they decide and no switch to turn them off.
`findings.guard_tiers` makes every other CONFIRMED or DEFINITE finding SUSPECT with
`details.lean` = `no checker: ...` (`findings.LEAN` has one entry per producer);
[findings.md](findings.md#tier-guards-airleanfindingspy) has the rule and
`tests/test_lean_tiers.py` the list of places that set a tier. Lean also searches in two places:
stage B runs on the Lean evaluator ("The evaluator as a stage B finder"), and prove mode
([prove.md](prove.md)) searches and decides in Lean. A search only proposes; the tier is the
decider's.

### Deciders and what each rests on

In the table below, "Proved" names the main theorems (the reference sections have the rest);
"Measured or assumed" names the hypotheses that are facts about the hardware or the input
("Assumptions and gaps"); "Tested only" names what links the decider to its inputs by tests, not
by proof.

| Verdict | Search | Lean decider | Proved | Measured or assumed | Tested only |
|---|---|---|---|---|---|
| Stage B faults: out of bounds, null or dead access, division by zero, `sdiv` overflow, `unreachable`, poison-like value used (DEFINITE, or CONFIRMED from it) | the Lean finder (`leaneval`, `airlean/leanstageb.py`) | the witness replay (`airlean-check`) and, for the kinds the monitor decides (`monitorlean.MONITORED`: out of bounds, division by zero, poison-like uses), the taint monitor (`monitorcheck`, or the finder's own run); each must keep the finding | `finding_definite_bits` and the scalar rules (`Sem/MonitorSound.lean`); vector, aggregate and `mfast` rules (`Sem/ShadowSound.lean`); `MemSh`, `loadSh`, `storeSh`, `callWrites` and `CollSh` (`Sem/MemShadowSound.lean`); the finder's findings, shadow rules, `fnext`, `Tensor` preservation, access sets and `runTgStep`/`runTg` (`Sem/FinderSoundFnext.lean`, `Sem/FinderSound.lean`, `Sem/FinderSoundSh.lean`, `Sem/Tensor.lean`); `judge_confirmed`, `judgeNonResident_confirmed`, `proveCycleReplay_confirmed`, `unknown_approx`, `approxOps_udiv` (`Check/Replay.lean`) | A-REPLAY, A-OBE (spin releases), the reciprocal and math tables, the fp32 flush on the exact value | region/may-write tables, calls, `MemSh` overlay / `Hz` log modes, and `RaceDet`; the evaluator against the reference interpreter ([leandiff.md](leandiff.md)) and the GPU; the recording reader |
| Stage B races, barrier divergence, misaligned access, inactive-lane and never-written values, stale tensors | as above | the witness replay (`Check/Race.lean`, `Check/Replay.lean`) | `racy_unordered`, `items_loop`, `exec_raceFree`, `judge_relaxed`, `judgeRace_refuted` | A-RLX, A-SIMD (a pair inside one SIMD group is not taken), A-REPLAY | that `everyText` checks its conditions; that the trace changes no move |
| Stage C DEFINITE (`--symbolic`) | `leaneval --symb` (`Symb/Search.lean`, `Symb/Sizes.lean`) | `Symb.solve` (in `leaneval`; `symbcheck` answers the same formulas from text) with Lean's LRAT checker | `holds_of_check_divFacts`; `concrete_sound_of_check`, `gepOK_concrete`, `privOK_concrete` for formulas built from the AIR (`oob-read`, `oob-write`, `div-by-zero`, `int-overflow`, symbolic-offset GEP and shared accesses, vectors/aggregates, scalar symbolic private `alloca` slots, helper calls) | none | the translated formula (`Tab.query`) for remaining fallbacks (`to_query`: e.g. overlapping/non-scalar symbolic private slots, atomics, symbolic-pointer stores into known bytes) |
| Inter-dispatch: dispatch race, host race, launch limit, GPU error, unwritten read | `airlean/hazard` (access sets from the Lean finder, `leaneval`) | `hazardcheck` | `definite_sound`, `verdictFast_eq`, `pairs_complete`, `race_definite`, `conflict_definite`, `capTier_strong` | A-CMD; the M4 ordering measurement (`hM4`) | the access sets and AIR facts Python sends |
| Metal API: use after free, concurrent use, validation | the recorder's events | `apicheck` | `definite_sound`, `excluded_access`, `concurrent_sound`, `residency_complete` | A-OBS, A-REPORT, A-RETAIN, A-RES, A-ACCESS | the AIR facts `quiet` and `uses` |
| Stage A and D CONFIRMED; tier guards, preview gate, known-bug labels; grid-axis wrap | `gpucheck`, `diffexec` (its reference run is `leaneval`'s stage D mode), `findings`, `pipeline.check_launch` | `verdictcheck` | `Verdict/Guards.lean`, `Verdict/Diffexec.lean`, `Verdict/StageA.lean`, `Verdict/StageD.lean` | the GPU observations; the 2^32 grid wrap | `Verdict/Py.lean`'s model of Python values |
| Float-CAS lint DEFINITE | `verdictcheck` `lint` (`air/lint.py` asks and words the finding) | `verdictcheck` `lint` | `findings_sound` | none | the Lean parser |
| CONFIRMED from GPU observations alone (fuzz GPU errors and worker crashes, metamorphic, boundary rows, large stride, large tensor, ggml) | the fuzzer, the bench, the ggml audit | `verdictcheck` `observed` | `confirmed_all` and one theorem per path | the observations | that a producer sends the runs it judged by |
| Fuzz value CONFIRMED | `airlean/fuzz` | `fuzzcheck` (the elements) and `verdictcheck` `observed` `fuzz` (the gate) | `judge_num_sound`, the bound theorems, `dotU_sound`, `rule_confirmed` | library ulps, flush slack, the exponential model, analysis facts | the Winograd tile term; addmm, masked and quantized underflow |
| 32-bit index overflow DEFINITE (`python -m airlean.overflow` with a recording) | `overflowcheck`: the interval check, then a search (`Overflow/Search.lean`, CaDiCaL with checked LRAT) of the rest for SUSPECT reports | `overflowcheck` | `inv_sound`, `clean_sound`, `run_sound`, `definite_sound`, the lowering's constructs | none | the composition of the lowering; the interval analysis (checked, not verified) |
| NaN origin, precision sites (leads and SUSPECT only) | `nan.py` (snapshots); the instruction searches in Lean (`leaneval --births`, `--precision`) | `nancheck` | `origin_named`, `birth_impossible`, `site_reported` | none | the snapshot counts; the Lean evaluator's values (`Nan/Run.lean`, not proved) |
| The coverage block, `--require-coverage` | `analyze.coverage` | `coveragecheck` | `full_iff`, `accounted`, `below_complete`, `appleReplayed_replayed` | none | the stage B report of a launch |
| `airlean prove`: PROVED | `proveCheck` | `proveCheck` | `prove_sound`, `prove_sound_sliced`, `prove_sound_order_indep`, `prove_sound_grid` | none | the spec's elaboration |

No analysis uses an SMT solver: every SAT answer (stage C, the overflow search, prove mode) comes
from CaDiCaL with an LRAT proof that Lean's verified checker accepts, or is a model Lean evaluates.
`airlean verify CERT` runs the witness replay on one certificate ("Recording reader and witness
certificates").

**Stage B's engine.** Stage B runs on the Lean evaluator alone (`leaneval`,
`airlean/leanstageb.py`), with the launch set up in Lean (`Rec/FinderCase.lean`), the sample of
`airlean/sampling.py` and the run limits of `airlean/runopts.py`. A launch it does not take is not
analysed, with its reason (`leanstageb.NOT_TAKEN`; "What the finder does not take"); a launch past
`leanstageb.MAX_THREADGROUPS` = 4,096 threadgroups runs its first 4,096 and says so in its notes.
The Python interpreter in `tests/sem_ref` is the differential reference of the tests only
([leandiff.md](leandiff.md)). The finder only proposes: the tiers are the monitor's and the
replay's.

### SUSPECT by design

Some findings stay SUSPECT however good the evidence of the run, because neither the hardware
nor the Metal specification promises the outcome the finding would claim, or because a claim
would rest on something AIRLean cannot check. These are not gaps to close.
[findings.md](findings.md#suspect-by-design) has the same two tables for users; here, the Lean
rule behind each.

| Class | The Lean rule |
|---|---|
| Apple code (MPS, MPSGraph) | `pipeline.cap_apple` caps it before any decider, and the guard fails every CONFIRMED or DEFINITE about Apple code (`violation_apple`) |
| A value from an approximate operation in an address, branch or divisor | The replay makes it poison (`unknowns`, `approxOps`; theorems `unknown_approx`, `approxOps_udiv`, `approxOps_denormal`) and the monitor taints it (`apx`); only the GPU's measured tables (`--math`, `Sem/MathTab.lean`) and, in the monitor and the finder, the reciprocal table (`--rcp`) make such a value exact |
| A fault whose address or condition rests on memory read after an out-of-bounds store | A-REPLAY: the replay drops the store, then runs the threadgroup again with every load unknown (`unknownLoads_load`); a fault reached before the store, or one that rests on no loaded value, is still confirmed |
| A spin-wait released only by a later threadgroup | `obe_hang`: with room for one threadgroup it never ends, and the recording does not bound how many fit; the replay answers "cannot check" ("Spin-waits on other threadgroups") |
| Schedule-dependent values | An atomic's returned value is tainted (`Atomics.rmw_old_values_differ`); a write/write of identical bytes is benign (`BenignRaces.flush_sound`) and never confirmed as a race; two accesses of one SIMD group are not taken (A-SIMD); a thread that returns before a barrier does not block it ([apple-gpu.md](apple-gpu.md) 1.4) |
| Data-only integer overflow, garbage times an exact zero, constant fill operands of inactive lanes | The monitor's rules: overflow poison that only reaches stored data is SUSPECT (`Rules.badUseTier`); garbage times an exact zero is tainted, not garbage (`mulSh`); a constant fill operand read from an inactive lane is tainted |
| A texture fault; a value read from a texture other than an in-bounds texel of a read-only texture made from a bound buffer | An out-of-range texture access is defined (MSL 2.2): no texture fault is claimed; other texture values are unknown (`texel_known`, `texel_exact`) |
| `precision-loss` | `nancheck` decides the site; the finding is a lead |
| A DEFINITE from GPU observations | An observation can only make a finding CONFIRMED (`verdictcheck`) |

Not by design, SUSPECT until the work is done ("Not done"):

| Class | Why it is SUSPECT now |
|---|---|
| A fault that rests on a fast fp32 division | The replay has no reciprocal table (`airlean-check` takes `--math`, not `--rcp`; `leaneval` and `monitorcheck` take both), so it keeps the quotient unknown |
| A race in a kernel with fences or ordered atomics | The replay judges races beside relaxed atomics only (`Check/Relaxed.lean`) |
| A value-dependent `simdgroup_matrix` claim without the GPU's measured tables | Without `--math` the replay and the monitor take a product as unknown (`mmaUnknown`, `unknownSh`) |
| A replay past its limits | Configurable via `AIRLEAN_REPLAY_MAX_BYTES` (`--max-bytes`), `AIRLEAN_REPLAY_MAX_STEPS` (`--max-steps`, default 2,000,000), `AIRLEAN_REPLAY_MAX_MOVES` (`--max-moves`), `AIRLEAN_REPLAY_MAX_TRACE` (`--max-trace`), and `AIRLEAN_REPLAY_MAX_RELEASES` (`--max-releases`, default 1,024; call depth capped at 256): "cannot check (limit: ...)" |

### Tool failures (exit 4)

A Lean decider never turns its own failure into a SUSPECT. The run stops with exit 4
([exit-codes.md](exit-codes.md)) when:
- an executable the run needs is missing or not built from the current sources
  (`leanexe.require`, which names `airlean setup --lean`; in an installed wheel, its recorded
  hashes do not match);
- it crashes, times out or answers something that cannot be read, or answers `error` where its
  caller treats that as a failure (`monitorcheck` could not read the case, `nancheck`,
  `verdictcheck` rejects a request, `symbcheck` rejects a query); a module the Lean parser
  rejects leaves its findings "cannot check" instead;
- Lean disagrees with the search in a way that means an AIRLean bug (`leanexe.disagree`): the
  replay refutes a finding the search called DEFINITE, the monitor gives SUSPECT or nothing in a
  complete run, a solver model does not satisfy the query, Lean refutes a stage C claim the
  search proved. Under pytest this raises `leanexe.Mismatch` instead.

### How the deciders are tested

Each decider has two kinds of tests. Its answers on a seeded set of inputs are frozen as
expected values under `tests/fixtures/` (`lean_answers/*.json.gz`, `*_expected.json*`); each
reference section names its fixture. A changed answer fails its test until the fixture is
regenerated on purpose, with the reason in the commit. Where Lean's inputs come from code that is
not proved (the recording reader, the AIR parser, the facts Python sends), executable
differential tests compare the two sides; each section names them. Python names cited in Lean
proof comments and single-file rows of the theorem tables below are checked by
`tests/test_lean.py::test_python_names_cited_by_the_proofs_exist` and
`tests/test_lean.py::test_theorems_named_in_docs_are_proved`.

The Lean re-check of the known bugs, the golden cases and the controls is summarised in
[findings.md](findings.md#tier-guards-airleanfindingspy); its full record is
[validation.md](validation.md#lean-re-check-of-the-known-findings).

## Trust base

To believe a CONFIRMED or DEFINITE finding you trust the following. The Python search and
CaDiCaL are not on the list: a wrong proposal or a wrong SAT answer is rejected by the decider
(or ends the run with exit 4); it cannot by itself make a finding CONFIRMED or DEFINITE.

1. **Lean's kernel and the three standard axioms** (`propext`, `Classical.choice`,
   `Quot.sound`). No proof uses `sorry`, `native_decide`, `bv_decide` or an added axiom
   ("Axioms" says how to check this).
2. **Lean's compiler.** The deciders run compiled code, including the LRAT checker of Lean's
   `Std` on SAT proofs. The project's code uses no `implemented_by`, `extern` or `unsafe`
   (`scripts/lean_forbidden.py`).
3. **Apple's AIR disassembler and Metal front end (`xcrun -sdk macosx metal-opt -S`, `metal`).**
   For metallib launches, `airlean-check` binds each witness certificate directly to the recorded
   library inside Lean (`AIRLean.Rec.Metallib`): `Recording.open` verifies the `.metallib` file's
   SHA-256 against the recording's library manifest, Lean parses the `MTLB` container to extract
   the kernel's bitcode slice and checks its SHA-256 (`bitcode_sha256`), and then invokes Apple's
   disassembler (`metal-opt -S`) to verify the textual `.ll` at `air_path` matches that bitcode
   (rejecting substituted AIR files). For runtime-compiled MSL source, the Metal compiler's
   source-to-AIR translation (`metal`) is likewise trusted.
4. **The models.** The theorems say that a decider's rule is sound for a Lean model: of AIR's
   integers (LLVM 14 semantics on `BitVec`), floats (IEEE 754 with Apple's flush and rounding
   rules), memory, a threadgroup's interleavings, Metal's command ordering and API, and the
   numeric error of the library operations the fuzzer checks. A model that differs from Metal
   makes a theorem true and a verdict wrong. The models' hardware hypotheses are listed under
   "Assumptions and gaps"; most are measured ([apple-gpu.md](apple-gpu.md)).
5. **The links that are tested, not proved:**
   - the recording reader (`Rec/`), against the Python reader (`airlean/recording.py`) and the
     format specification ([recording-format.md](recording-format.md));
   - the AIR parser (`IR/Parse.lean`), against the reference parser in `tests/air_ref` and by
     printing and parsing again (`tests/test_lean_parse.py`);
   - the Lean evaluator, against the reference interpreter `tests/sem_ref` (`python
     tests/leandiff.py compare`, [leandiff.md](leandiff.md)) and bit-exact against the GPU
     (`tests/test_sem_gpu.py`);
   - the facts and observations Python sends to a decider (access sets, AIR facts, GPU runs),
     each named in the "Tested only" column above;
   - the parts of the finder and the monitor that "Soundness of the monitor's DEFINITE" and
     "Soundness of the finder" list as not proved. Parallel threadgroup execution
     (`tg_threads > 1` in `Sem/EvalDriver.lean`) is kept out of the DEFINITE trust base:
     whenever a run that committed parallel threadgroups produces any finding (of any kind or
     tier), any `unwritten` use, or a stopped/nonterminating launch (`needsSeqRecheck`),
     `LeanEval.recheckPar` re-runs the same threadgroups sequentially (`tg_threads = 1`) and
     emits the result only when both runs agree (`status = "error"`, exit 4 on any mismatch;
     `LeanEval.recheckParVerdict_definite_agreed`).

## Theorems

All theorems use only the three standard axioms; there is no `sorry` and no `native_decide`
("Axioms"). Each table row names a file of `lean/AIRLean/` and theorems in it; the reference
sections give the definitions and the remaining theorems.

### Concurrency and scheduling

| File | Theorem | Statement |
|---|---|---|
| `Epoch.lean` | `final_unique` | In one barrier interval, if the threads' access sets do not conflict (no address written by one thread is read or written by another), every complete interleaving reaches the same final memory and thread states. |
| `EpochSeq.lean` | `seq_sound` | The check the interpreter actually performs -- run the threads one after another and verify that the **measured** access sets do not conflict -- implies the hypothesis above, and the result of the sequential run is the result of every interleaving. |
| `Phases.lean` | `epoch_det`, `phased_det`, `phased_seq_det` | The same conclusion for a whole kernel seen as a sequence of barrier-separated intervals, in a model where SIMD-group collectives (`simd_sum`, shuffles, ballot, prefix operations, ...) fire asynchronously per SIMD group inside an interval. Treating collectives as global interval boundaries would be unsound on hardware, so the model does not. |
| `Atomics.lean` | `atomic_final_unique` | In one barrier interval, schedule independence (same final memory and thread states for every complete interleaving) also holds when some addresses are updated only by atomic read-modify-writes with pairwise commuting updates whose returned values are unused, or only by plain writes whose last values agree. |
| `Atomics.lean` | `lastSame_of_same_value`, `atomicOK_of_op`, `AOp.comm`, `AOp.assoc` | The interpreter's same-value rule satisfies the write/write condition; RMWs with one commutative and associative operation satisfy the atomic condition; Metal's 32-bit `add`, `and`, `or`, `xor`, unsigned and signed `min`/`max` are commutative and associative. |
| `Atomics.lean` | `rmw_old_values_differ` | The old values returned by RMWs are **not** schedule independent: two `atomic_fetch_add(&x, 1)` end with the same `x` but return `0`/`1` or `1`/`0`. |
| `Barriers.lean` | `barrier_progress` | If every thread of a threadgroup executes the same number of barriers, every schedule terminates with all threads returned (no infinite execution, no stuck state). |
| `Barriers.lean` | `barrier_deadlock` | If two threads execute different numbers of barriers, no schedule lets all threads return: every execution gets stuck after finitely many steps with a thread waiting at a barrier forever and another thread returned. |
| `Barriers.lean` | `same_sites_no_report`, `apple_no_deadlock`, `apple_terminates`, `reach_apple_iff` | Threads with the same sequence of barrier call sites never wait at different sites at once (no `barrier-divergence` report); under the Apple scheduler (returned threads do not block) nothing deadlocks; with uniform barrier counts the Apple and specification schedulers have the same executions. |
| `Grid.lean` | `grid_final_unique`, `grid_seq_det`, `tg_det`, `grid_phased_det` | Threadgroups sharing device memory: if every threadgroup alone is deterministic and their device footprints do not conflict, every interleaving of all threads ends in one state, the one the interpreter's threadgroup-by-threadgroup run reaches. A threadgroup whose interpreter run passes the per-interval race check is deterministic. |
| `Simd.lean` | `lockstep_order`, `divergent_unordered` | Under the lock-step assumption A-SIMD: across a reconvergence point every instruction of the first part is issued before every instruction of the second, in every execution; the two arms of a branch can be issued in either order. |
| `SimdOrder.lean` | `before_ordered`, `arms_both_orders` | The same two facts for instructions nested anywhere outside loops: if `i` is before `j` (a reconvergence point between them), no lock-step execution issues `j` before `i`; if they are in the two arms of one branch, both orders occur for any two active lanes. |
| `SimdPhases.lean` | `phaseRaceFree_of_raceFree`, `epoch_det_sg`, `phased_det_sg` | `epoch_det` / `phased_det` with the interpreter's weaker race check `PhaseRaceFree`: two lanes of one SIMD group may conflict when a collective (or `simdgroup_barrier`) lies between the accesses. No lock-step assumption is needed: a collective fires only once every live lane of the group waits at it. |
| `AccessSets.lean` | `safeB_iff`, `indepB_iff`, `crossB_iff` | The Boolean checks `accesscheck` runs on exported access tables are equal to the definitions (`Atomics.Safe` per barrier interval; `Grid.Indep` across threadgroups, and `CrossOK`: `Grid.Indep` or atomics only). |
| `Sem/GroupSpec.lean` | `loop_star`, `loop_run`, `run_unique`, `sched_indep` | The Lean threadgroup scheduler (`Sem/Group.lean`): a clean run under any schedule (every thread returned; no atomic, fence or scheduler note) is a complete execution of `Phases`'s model; if its access table passes `TableExcl`, it is the checked run `Phases.Run`, so every complete execution of the model, and every other clean run under any schedule, ends in the same thread states and memory. |
| `Sem/GroupSpec.lean` | `eval_loop_run`, `eval_sched_indep` | The same for the evaluator's threads (`Sem/GroupEval.lean`: the evaluator with thread-private memory, every shared access a scheduler request): a clean run with an exclusive table is `Phases.Run` of the model whose thread step is the evaluator's, and every clean run under any schedule ends with the same thread states (registers, private memory, collective marks) and memory. |
| `Sem/GroupSpec.lean` | `raceFree_of_table`, `tableExcl_iff`, `load_steps`, `store_steps`, `act_sim`, `fireSg_sim`, `fireBarrier_sim` | The steps: footprints recorded in the scheduler's table give `Phases.RaceFree`; a load or store of `n` bytes is `n` byte steps of the model; each scheduler move (request, collective firing, barrier) is a run of model steps. |
| `Progress.lean` | `obe_terminates`, `obe_hang`, `obe_hang_needs_all` | Threadgroups launched in index order, at most `C` resident: if every spin-wait is released by an earlier threadgroup (or earlier inside its own), every execution finishes for every `C ≥ 1`; if `C` consecutive threadgroups each wait for a later one beyond them, none does; one threadgroup waiting for a later one is not enough for a hang. |
| `BenignRaces.lean` | `final_unique_of_agree`, `flush_sound`, `pairwise_sound`, `recNew_last` | Plain writes to one word in one interval: if every writer's last value of each byte agrees, every interleaving of the same per-thread writes ends with the same word; `flush_ww`'s and `_same_value`'s checks on records that keep each thread's own last value per byte imply that. *(Note: the runtime `benign` label emitted by `Sem/RaceDet.lean` and consumed by `analyze.dismiss_benign_races` is tested against this model rather than proved end-to-end.)* |
| `BenignRaces.lean` | `word_snap_unsound`, `word_snap_fixed` | With the whole word as a thread's snapshot, `flush_ww` calls a two-thread byte race benign whose two interleavings end differently; the per-byte snapshot rejects it. |
| `BenignRaces.lean` | `tas_final`, `tas_old_value_differs` | Any number of plain `if (p(flag)) flag = K;` instances, the loaded value used for nothing else: every complete interleaving ends with the flag `if p x0 then K else x0`. An instance that kept the loaded value ends differently in two schedules. |
| `Sem/GroupAll.lean` | `star_istart`, `raceFree_suffix`, `run_istart`, `exec_raceFree`, `loop_raceFree_all`, `tableExclB_iff` | If one execution passes `RaceFree` in every barrier interval (`Phases.Run`), every execution of every interval from every interval start of every execution passes it: no schedule has a race. For the scheduler: after one clean run whose table passes `TableExcl` (`tableExclB`), no execution of the threadgroup under any schedule has a race. |
| `AccessGroup.lean` | `mem_badU`, `mem_badD`, `badU_nil` | `accesscheck` prints a byte of a barrier interval (`u`) exactly when the table's accesses to it, in table order, are not `Safe`, and a device byte (`d`) exactly when its accesses across threadgroups are not `CrossOK`. |
| `Sem/GroupTable.lean` | `accsOf_toLine`, `badU_nil_iff` | On the Lean scheduler's own table, `accesscheck`'s per-byte lists are `GroupSpec.accsAt`, so it prints no `u` line exactly when `TableSafe` holds. |
| `PhasesLast.lean` | `epoch_detL`, `phased_detL`, `last_writer` | `epoch_det` and `phased_det` under `RaceFreeL`: every address is exclusive, or read by no thread with every writer's last value the same. |
| `Sem/GroupSafe.lean` | `loop_runL`, `run_uniqueL`, `sched_indepL`, `tableSafe_iff`, `raceFreeL_of_table` | `loop_run`, `run_unique` and `sched_indep` with `TableSafe` (`safeB`, the check `accesscheck` makes: `Excl`, `AtomicOK` or `LastSame` at every byte of every interval) in place of `TableExcl`. |

### Evaluator semantics: integers, floats, memory, parser

| File | Theorem | Statement |
|---|---|---|
| `Sem/Layout.lean` | `struct_field_fits`, `struct_field_aligned`, `struct_size_aligned` | Every field of a struct layout ends within the struct's size; in a non-packed struct each field's offset is a multiple of its alignment, which is at most the struct's, and the size is a multiple of the struct's alignment. |
| `Sem/Mem.lean` | `load_store_int`, `load_store_float`, `load_store_ptr` | A load after a successful store of the same scalar type at the same pointer returns the stored value (`i1` to `i64`, every float format with its exact bits, pointers with their allocation and offset), with no byte uninitialised. |
| `Sem/Mem.lean` | `store_frame`, `store_shape`, `access_live`, `access_oob_iff`, `access_dead`, `access_null` | A store changes no byte outside the stored range and no allocation's size or liveness; an access through a live allocation faults `oob` exactly when it is not within `[0, size)`; through a dead one `dead`; through null `nullDeref`. |
| `IR/Kernel.lean` | `parseKernel_roots`, `parseKernel_closed`, `parseKernel_ok`, `checked_ok` | The module `parseKernel` extracts for a kernel (the functions reachable from that kernel in the whole `.ll`) contains the body of the kernel, every static initialiser, and every callee named by its functions whenever the `.ll` defines them: a run starting at the kernel or a static initialiser and calling only named functions never misses a definition present in the file. |
| `IR/Devirt.lean` | `cases_iff` | The `switch` a call through a recorded visible function table becomes has a case `k` calling `e` exactly when entry `k` of the recorded table is set to `e`: an entry not set, or an index past the table, reaches the default, which stops the run. |
| `IR/CFG.lean` | `closedB_iff`, `trivial_closed` | The check every region (branch to immediate post-dominator) passes before the monitor uses it is the closure `TaintNIFull.ni` needs; the post-dominator computation itself is not trusted. |
| `Sem/Paged.lean` | `flat_get`, `flat_setByte`, `get_touch`, `mem_segs`, `segs_covers` | A store of lazily filled pages reads as its flat bytes, a byte written is the flat store's `set!`, filling a page changes no byte read, and an access's page pieces lie in its range and cover it. |
| `Sem/Sparse.lean` | `flat_store`, `load_eq`, `allInit_eq`, `get_touch` | A sparse buffer's paged store and load are `Concrete.bytes`' store and load on the flat data and byte states; filling its pages changes no byte read. |
| `Sem/FastGep.lean` | `gep_eq`, `ops_gep`, `allocF_eq`, `sext_eq`, `wrap_eq` | The finder's GEP (64-bit indices through `Int64`, no wrap of an offset already in range, element sizes of floats, pointers, i8 and arrays of them without the layout tables) is `Concrete.gep`, so `leaneval`'s operations are `Concrete.ops`. |
| `Sem/Int.lean` | `add_eq`, `sub_eq`, `mul_eq`, `and_eq`, `or_eq`, `xor_eq`, `shl_eq`, `lshr_eq`, `ashr_eq`, `udiv_eq`, `urem_eq`, `sdiv_eq`, `srem_eq`, `icmp_eq`, `rel_trunc`, `rel_zext`, `rel_sext` | For every width 1 to 64 and every flag (`nsw`, `nuw`, `exact`), the executable `UInt64` integer operations return what the LLVM 14 specification on `BitVec w` (`Sem/IntSpec.lean`) returns: the same value, poison in the same cases, the same division fault. |
| `Sem/Int.lean` | `abs_eq`, `rel_umax`, `rel_smin`, `rel_ctpop`, `ctlz_eq`, `cttz_eq`, `rel_bitreverse`, `rel_bswap`, `rel_fshl`, `rel_fshr`, `saddo_eq`, `umulo_eq`, `rel_addSat`, `rel_subSat` | The same for the LLVM integer intrinsics the interpreter models (`min`/`max`, `abs`, bit counts, `bitreverse`, `bswap`, funnel shifts, `*.with.overflow`, saturating add and subtract). |
| `Sem/Int.lean` | `rel_mulHi`, `rel_madHi`, `rel_madSat`, `rel_hadd`, `rel_rhadd`, `rel_absDiff`, `rel_clamp`, `rel_median3`, `rel_rotate`, `rel_mul24`, `rel_mad24`, `extractBits_eq`, `insertBits_eq` | The same for the AIR integer intrinsics of `tests/sem_ref/intrinsics.py` (`air.mul_hi`, `mad_hi`, `mad_sat`, `hadd`, `rhadd`, `abs_diff`, `clamp`, `max3`/`min3`/`median3`, `rotate`, `mul24`, `mad24`, `extract_bits`, `insert_bits`, ...). |
| `Sem/FloatProof.lean` | `roundG_toNat`, `round_pack`, `classify` | The executable rounding of `Sem/Float.lean` (`roundE`) is round-to-nearest-even with gradual underflow and overflow to infinity, as is Lean core's `round` followed by `pack`; its field extraction (`isNaN`, `isInf`, `isZero`, `mant`, `expo`, `neg`) agrees with core's `unpack` on every bit pattern. |
| `Sem/FloatProof.lean` | `cvt_eq`, `ofInt_eq`, `half_bin`, `mul_eq` | On every input bit pattern the integer softfloat returns the bits of the IEEE specification (`Sem/FloatSpec.lean`): conversions between binary16, bfloat16, binary32 and binary64; integer to float for magnitudes below `2^63`; binary16 `fadd`, `fsub`, `fmul`; `fmul` in bfloat16 and binary32. |
| `Sem/FloatProof2.lean` | `rneN_scale`, `rneN_sticky`, `rneN_class`, `roundE_sticky`, `rwa_pack` | Rounding sees only which interval between halfway points a value is in: a value given with more bits rounds alike, a value strictly between `M` and `M + 1` units rounds like its sticky form `M + 1/2` when a bit of `M` is dropped, and like `M + c/4` (`c`: zero, below, at or above one half) when none is; the executable rounding with a sticky bit and core's `roundWithAccuracy` are both that rounding. |
| `Sem/FloatProofAdd.lean` | `addFin_eq`, `add_eq`, `sub_eq`, `fma_eq`, `bf_add`, `bf_sub`, `fma_bf` | `fadd`, `fsub` and `fma` of the softfloat return the specification's bits for every input in binary16, bfloat16 and binary32, the sticky path included; bfloat16 add and sub rounded through binary32 (`roundBf`) and Apple's bfloat16 fma (a binary32 fma converted) are `bfOf` of IEEE results. |
| `Sem/FloatProofDiv.lean` | `isqrt_eq`, `div_eq`, `bf_div`, `sqrt_eq`, `bf_sqrt` | The same for `fdiv` and square root (the executable keeps at least 30 quotient or root bits and a sticky bit, the specification a shorter quotient or root and an `Accuracy`), and their bfloat16 versions through binary32. |
| `Sem/FloatProofRem.lean` | `rem_eq`, `bf_rem`, `bf_mul`, `trunc_eq`, `fptoi_eq`, `fsat_eq` | The same for `frem` and bfloat16 `fmul`/`frem` through binary32; float to integer truncation (`truncI`) is the specification's in every format; `fptosi`/`fptoui` are poison exactly for NaN, infinities and out-of-range values; the saturating `air.convert` clamps the truncation (NaN 0, infinities the bounds). |
| `Sem/FloatProofApple.lean` | `unpack_flush`, `key_compare`, `minmax_eq`, `fmax3_eq`, `fmedian3_eq`, `clamp_eq`, `saturate_eq`, `fcmp_eq`, `roundBf_bfOf`, `fcvt_eq`, `fpext_eq`, `fptrunc_eq`, `convertF_eq`, `ofIntR_all`, `itof_eq`, `roundInt_eq`, `roundOp_eq` | The Apple layer as IEEE operations plus flush: `flush` makes a subnormal a zero of its sign; `key` orders patterns as IEEE comparison does; min/max, median, clamp, saturate and `fcmp` compare the flushed values with the NaN and tie rules and return the unflushed operand; `roundBf` is `bfOf` of the binary32 and bfloat16 roundings; conversions, integer to float (every 64-bit magnitude) and floor/ceil/trunc/rint/round equal their specifications. |
| `Sem/FloatProofLayer.lean` | `bin_eq`, `bf_bin`, `binop_eq`, `wrapBin_eq`, `sqrt_eq`, `fma_eq` | Every binary operation of the core equals the specification; the Apple `binop`, `wrapBin`, `sqrt` and `fma` are IEEE operations with binary32 inputs and result flushed under `ftz`, binary16 never flushed, bfloat16 through binary32 (`bfOf`). |
| `Sem/Eval.lean` | `applyMoves_get`, `applyMoves_other`, `phi_swap` | The evaluator's phi nodes on an edge are a parallel assignment: with distinct destinations each register receives its source's value from before the edge, other registers keep theirs; `%a = phi [%b]; %b = phi [%a]` swaps. |
| `Sem/Eval.lean` | `run_add`, `run_mono`, `step_hook_irrelevant`, `run_hook_irrelevant` | Running `n + k` steps is running `n`, then `k` if no event came, so a larger step budget never changes how a run ends; the trace hook never changes the event, thread or memory a step or run ends with. |
| `Sem/MathTab.lean` | `ops_untabled`, `ops_tabled` | With the GPU's math tables (`--math`) the primitives change only the calls of tabled functions, and give such a call the tables' value on every lane. |
| `Sem/Texture.lean` | `texel_exact`, `readSh_false`, `decode_uint`, `store_uint` | In the stage B finder a backed texel read is exact only when no texture write or tainted region may have written the texel, its bytes were exact, the access is not tainted and the bytes loaded are the ones its buffer held at the launch's start; an unsigned texel reads as its little-endian channels and a write of an unsigned lane saturates, as in `texture.decode` and `texture.encode`. |
| `Sem/IntVProof.lean` | `ints_enc`, `binop_eq`, `binop_div_poison`, `binop_div_dividend`, `icmpV_eq`, `select_eq`, `cast_trunc`, `cast_zext`, `cast_sext`, `freeze_eq` | The `Val` entry points of `Int.V` on scalar operands (value or poison, width 1 to 64) equal the `BitVec` specification: `lift2` for operations that cannot fault, `liftDiv` for division (a poison divisor is `poisonUse`; a poison dividend is poison unless the divisor is 0). |
| `Sem/IntVProof.lean` | `lift_vec`, `lift_lane`, `lift_mismatch`, `binop_vec`, `select_vec`, `intrinsic_llvm`, `intrinsic_air`, `llvm_smax`, `llvm_sadd_with_overflow`, `air_mul_hi`, `air_extract_bits` | A vector instruction is the scalar one lane by lane (scalars replicated, vectors of different lengths `unsupported`); intrinsic names dispatch to `llvmIntr`/`airIntr`, and each modelled `llvm.*` and `air.*` integer intrinsic equals its specification. |

### Taint monitor and stage B finder

| File | Theorem | Statement |
|---|---|---|
| `TaintNI.lean` | `ni`, `definite_fault_real` | The interpreter's taint monitor (data taint, may-write taint of tainted branches' regions and of stores through tainted addresses, DEFINITE only with untainted condition and path): a fault it calls DEFINITE is a fault of every run that starts from the same exact bytes and finishes, whatever the generated bytes hold. |
| `TaintNI.lean` | `needs_termination` | "Every valuation reaches the fault" is false: another valuation can loop forever before it. |
| `TaintNIFull.lean` | `ni` | The same monitor on a small-step CFG semantics with any primitive operations, poison-like values, undetermined results (an oracle) and byte memory: a fault it calls DEFINITE ends every terminating run from a state that agrees on the exact registers and bytes, or that run faults earlier. |
| `Sem/Rules.lean` | `tierOf_definite`, `oobTier_definite`, `divTier_definite`, `divOverflowTier_definite`, `unreachableTier_definite`, `badUseTier_definite`, `badUseTier_raise`, `badUseTier_garbage_branch`, `branch_enters` | Each verdict rule of the executable monitor says DEFINITE only with an untainted path and exact shadows (for a poison-like use: an untainted poison-like value), the condition under which `TaintNIFull.mstep` flags a fault DEFINITE. |
| `Sem/Rules.lean` | `ni_join`, `mulSh_exact`, `freeze_exact` | The level monitor (`joinView`: exact when the operands are and the result is determined) meets `TaintNIFull`'s obligations for every semantics; approximate operations are their own non-exact class. |
| `Sem/Monitor.lean` | `accessTier_definite`, `divTier'_definite`, `badUse_sound`, `finding_definite_holds` | Every finding the monitor run alongside the evaluator reports carries the path and shadows its tier was decided from, and a DEFINITE one holds `Basis.Holds`: an untainted path and an exact deciding shadow (the `Rules` conditions). |
| `Sem/Monitor.lean` | `scalarSh_exact`, `scalarSh_refines_join`, `writeSh_high` | A scalar result shadow is exact only when its operands are and the operation is not approximate, so then `joinMon`'s level is exact too (the monitor is at least as tainted as `Rules.ni_join`'s view); every write under a tainted path is raised. |
| `Sem/Monitor.lean` | `lvlCode_join`, `codeLvl_lvlCode` | The finder's fast path codes a shadow level as a byte: the join of two levels is the bitwise or of their codes, and decoding gives the level back. |
| `Sem/Finder.lean`, `Sem/FinderUnbound.lean` | `unboundFnd_definite`, `null_access_definite` | The stage B finder's access through null stays DEFINITE only when the null cannot be a buffer argument the launch never binds (`mayBeUnbound`: its address roots are known, in the kernel, and none is such an argument); a null from `setBuffer:nil` or a constant may be. Such a DEFINITE access faults `nullDeref` in the replay's memory and rests on the monitor's basis. |
| `Sem/MonitorAddr.lean` | `gaSubst_ptr`, `comb_clean`, `matAddrSh_clean`, `unknownLvl_inexact` | The taint monitor moves a raw GPU address only into the recorded range that holds it, at the address minus the range's start; a `simdgroup_matrix` element address is untainted only when the pointer, origin and stride all are; a value not computed is never exact. |
| `Sem/MonitorSound.lean` | `mstep_o`, `mfast_o`, `mslow_o` | A monitored step's evaluator outcome is `Eval.step`'s with the unit hook: the fault a finding reports happened in the concrete evaluator for the run's inputs. |
| `Sem/MonitorSound.lean` | `join_bitsExact`, `ni_bits`, `resSh_refines_bits`, `scalarSh_refines_bits`, `mulSh_bitsExact`, `fmaSh_bitsExact`, `freeze_refines_bits`, `finding_definite_bits`, `gepOob_join_uninit` | `TaintNIFull.ni` holds for the evaluator's scalar shadows with a view in which garbage (uninitialised, inactive-lane, stale, racing data, undef) differs between runs (`bitsView`); the scalar result rules refine that monitor, and every DEFINITE access, division, `sdiv` overflow and `unreachable` rests on deciding shadows whose bits are the same in every run. |
| `Sem/MonitorSound.lean` | `join_tagAgree`, `approx_tagAgree`, `badUse_tag` | Joins keep a value poison-like in both runs, an approximate result promises nothing, and a DEFINITE use of a poison-like value uses one in both runs. |
| `Sem/ShadowSound.lean` | `shd_clean_bitsExact`, `shd_summary_bitsExact`, `shd_map_not_bitsExact`, `shd_raise_not_bitsExact`, `shd_approx_not_bitsExact`, `shd_join_bitsExact`, `markNew_bitsExact`, `opSh_bitsExact`, `freezeSh_bitsExact`, `opndCode_lt4`, `fastLvl_spec` | Total vector and aggregate shadow operations preserve `allBitsExact` / never produce exact bits from inexact inputs (`Shd.join`, `markNew`, `opSh`, `freezeSh`, `Shd.map`, `Shd.raise`, `Shd.approx`); whenever `mfast` fires, the path is clean, every operand is a clean scalar, and `codeLvl (fastLvl ...)` equals the exact `Lvl.join` of operand levels. |
| `Sem/ShadowSound.lean` | `selectSh_agree`, `extractElementSh_agree`, `insertElementSh_agree`, `shuffleSh_agree`, `extractValueSh_agree`, `insertValueSh_agree` | Lane-wise relational soundness (`ShdAgree`) of vector and aggregate shadow operations against concrete `Eval` values, covering scalar and vector `select`, `extractelement`, `insertelement`, `shufflevector`, `extractvalue`, and `insertvalue`. |
| `Sem/MemShadowSound.lean` | `byteAt_fillBytes`, `byteAt_setBytes`, `scanBytes_spec`, `pagedScan_spec`, `pagedSet_spec`, `memSh_store_byte`, `memSh_load_bitsExact`, `memSh_exactIn_iff`, `memSh_taint_inexact`, `memSh_store_load_bitsExact` | Exact byte-array and paged-buffer specifications for `MemSh` in flat mode (`ov = none`): stored bytes read back with their exact tag, `MemSh.load` / `MemSh.exactIn` are exact iff every byte in range is exact with no bad mark in range, and `MemSh.taint` makes every byte in range inexact. |
| `Sem/MemShadowSound.lean` | `leafFast_eq_load`, `loadSh_bitsExact`, `storeSh_sound`, `callWrites_sound`, `collShs_reduce_bitsExact`, `collShs_scan_bitsExact`, `collShs_mma_bitsExact` | Typed memory shadow soundness (`loadSh`, `storeSh`, `leafFast`, `callWrites` for `memset`/`memcpy`/`frexp`) on flat memory maps, and `CollSh` soundness for SIMD-group reductions, scans, and `simdgroup_matrix` multiply-accumulate. |
| `Sem/EvalModel.lean` | `evalSem_ok`, `regions_ok`, `rootsOKB_iff`, `eval_step_sim`, `eval_run_reach`, `eval_ni_bits`, `eval_ni_concrete` | Builds a total `TaintNIFull.Sem` instance (`evalSem`) directly from `Sem/Eval.lean` and `Sem/Concrete.lean` with proven byte encoding length, pointer provenance (`evalSem_ok`), exact divisor/overflow fault dependencies (`evalDeps`), CFG region closure (`regions_ok`), and decidable root-table checking (`rootsOKB_iff`); proves single-step and multi-step simulation of the single-function, private-memory evaluator fragment (`eval_step_sim`, `eval_run_reach`) and end-to-end `bitsMon` concrete noninterference (`eval_ni_bits`, `eval_ni_concrete`). |
| `Sem/FinderSound.lean` | `accessFnd_definite`, `nullFnd_definite`, `misFnd_definite`, `conv_definite`, `rawAcc_suspect`, `texFnd_oob_suspect`, `texFnd_race_definite` | The findings the stage B finder makes outside the monitor (shared, null, misaligned and texture accesses, unmapped raw addresses, the monitor's findings converted) are DEFINITE only on the monitor's basis (a racing read's use: on an untainted path, the race being the replay's; a texture race only when `exact = true` with rule `"race-texture"`), and never for an unmapped raw address or a texture out of range; an access through null faults in the replay's memory. |
| `Sem/FinderSound.lean` | `add1_defOK`, `add_defOK`, `addAll_defOK`, `sharedAcc_eq_some`, `sharedAcc_replay`, `act_fault`, `act_stop` | The run's table of findings never makes a finding DEFINITE that no rule made DEFINITE; a shared-memory access the finder refuses is out of bounds in the replay's memory (`Mem.access`) and one it accepts does not fault there, when the two tables have the same sizes; a fault the finder does not answer ends the run with an error, an interpreter stop as stopped. |
| `Sem/FinderSound.lean` | `hzRec_sets`, `hzRec_mono`, `hzRec_exact_bit`, `access_hzRec`, `flush_defOK`, `finalize_defOK`, `barrierCheck_defOK`, `simdBarCheck_defOK`, `tport_hz_mono`, `tport_defOK`, `tensorStep_hz_mono`, `tensorRun_hz_mono`, `tensorStep_defOK`, `tensorRun_defOK`, `runTgStep_defOK`, `runTgStep_hz_mono`, `runTg_defOK`, `runTg_hz_mono` | Access-set mask soundness in direct mode (`log = none`): `Run.hzRec` sets bit 1 (exact) or bit 2 (tainted) on every tracked byte in range, never clears any bit, sets bit 1 only when untainted, and `Run.access` records with `taint = s.rtaint` when `!s.quiet`. Run-loop invariants: `flush`, `finalize`, `barrierCheck`, `simdBarCheck`, every tensor port op (`tport_hz_mono`, `tport_defOK`), `tensorStep`, `tensorRun`, every move of `runTgStep`, and the full totalized threadgroup loop `runTg` preserve `DefOK ∧ PendingFndOK ∧ ThsOK` (under pure rule obligations `RuleOK P`, with `hfnext`/`htensStep`/`htensRun` discharged) and `HzValid` / `HzMono` unconditionally. |
| `Sem/FinderSoundFnext.lean` | `isFinderDefRule_in_ruleIdList`, `elemLoad_fndOK`, `elemStore_fndOK`, `elemPrivLoad_fndOK`, `elemPrivStore_fndOK`, `fnextFuel_resOK`, `fnext_resOK` | Structural soundness of the stage B finder's per-thread inner loop (`fnext` via `fnextFuel`) and shared/private element helpers (`elemLoad`, `elemStore`, `elemPrivLoad`, `elemPrivStore`): every DEFINITE finding emitted into `acc.fs` carries a registered non-suspect-only rule (`isFinderDefRule_in_ruleIdList`) and satisfies `FndOK P` under `RuleOK P`, while preserving `YieldOK P` and `PendAtOK P` across every step, discharging `hfnext` in `Sem/FinderSound.lean`. |
| `Sem/Tensor.lean` | `TProg.exec_preserves`, `anyCall_preserves`, `runMatmul_preserves`, `runConv_preserves` | Free-monad (`TProg`) relational/invariant preservation over `Tensor.Port` operations: any invariant `I` and reflexive-transitive relation `R` preserved by `port.ld`, `port.st`, and `port.edge` are preserved across `Tensor.anyCall`, `Tensor.runMatmul`, and `Tensor.runConv`, discharging `htensStep` and `htensRun` in `Sem/FinderSound.lean`. |
| `Sem/FinderSoundSh.lean` | `taintOne_not_bitsExact`, `ptrSh_not_bitsExact`, `racySh_not_bitsExact`, `raise_not_bitsExact`, `schedDep_rmw`, `partShadow_bitsExact`, `partVal_agree`, `partVal_trunc`, `partVal_and`, `partVal_lshr`, `partVal_ashr`, `partOp_trunc`, `partOp_and`, `partOp_lshr`, `partOp_ashr`, `untie_lane`, `untie_spec` | The finder's own shadow rules never give exact bits from an inexact input; a narrowed read of partly initialised bytes is exact only when the bits it keeps are, and the narrowing is `Sem.Int`'s `trunc`, `and`, `lshr` and `ashr`; stage D's `untie` makes an `fmin`/`fmax` exact only when the operand order and tie rule cannot change it. |
| `Sem/RuleIdsCited.lean` | `badRule_cited`, `raceRule_cited`, `decide_rule_cited` | The rule ids the finder computes for a bad value's use and a race, and stage D's, are ids of the table `ruleIds` (docs/findings.md "Rule ids"). |
| `Sem/EvalDriver.lean` | `parSeqAgree_findings_eq`, `hasDefinite_implies_needsSeqRecheck`, `recheckParVerdict_needs_agreed`, `recheckParVerdict_definite_agreed`, `recheckParVerdict_unrechecked_no_definite` | Contract for `leaneval`: any parallel-TG run containing any finding (of any kind or tier), any `unwritten` use, or a stopped/nonterminating launch (`needsSeqRecheck`, implied by `hasDefinite`) is accepted by `recheckParVerdict` only when the sequential (`tg_threads = 1`) recheck succeeded and agreed on all checked fields (`parSeqAgree`, including `findings`, `steps_per_threadgroup`, `memory`, `access`, `unwritten`, `simd`, and stop status); an un-rechecked parallel run cannot carry any finding or DEFINITE verdict. |
| `Sem/MonitorDriver.lean` | `run_add_definite_mono`, `run_add_definite_requires_definite`, `jsonOf_error_not_ok` | Contract for `monitorcheck`: `Run.add` never downgrades a DEFINITE finding and never produces a DEFINITE entry unless one was already DEFINITE or the added finding itself has tier `.definite`; an errored or unsupported run never reports `"status": "ok"`. |
| `Sem/SpecUlp.lean` | `ordKey_ofOrdKey`, `ordKey_le_top`, `ordKey_stepDown_le`, `ordKey_le_stepUp`, `enclose_mem`, `fcmpIv_olt_sound`, `fcmpIv_ogt_sound`, `fcmpIv_ole_sound`, `fcmpIv_oge_sound`, `fcmpIv_overlap_none` | Order-preserving IEEE float-key bijection and ULP interval soundness: `enclose` contains the nominal float value, ordered comparisons (`olt`/`ogt`/`ole`/`oge`) decided by `fcmpIv` hold for every float in the interval, and overlapping intervals return `none` (capping the branch at SUSPECT). |
| `Sem/PackedFloat.lean` | `fp4E2M1_roundtrip`, `fp8E4M3_finite_roundtrip`, `fp8E5M2_nonnan_roundtrip`, `fp8UE8M0_nonnan`, `fp4E2M1_rtz_roundtrip`, `fp8E4M3_finite_rtz_roundtrip`, `fp8E5M2_nonnan_rtz_roundtrip`, `fp8E5M2_finite_sat_roundtrip`, `fp8E4M3_inf_saturates`, `fp8E5M2_inf_saturates`, `fp4E2M1_inf_saturates`, `fp8UE8M0_mx_scale_positive_finite`, `fp4E2M1_mx_plane_nibble_roundtrip` | Packed macOS 27 FP4/FP8/MX scale formats (`E2M1`, `E4M3`, `E5M2`, `UE8M0`): RNE/RTZ/saturating round-trip identities, ±Inf saturation guarantees, positive finite MX scale decoding, and FP4 MX-plane nibble packing/unpacking round-trip. |

### Witness replay

| File | Theorem | Statement |
|---|---|---|
| `Check/Replay.lean` | `judge_confirmed` | The replay confirms a fault finding only if no thread of the run made a choice (undef, `undef` handed to the scheduler, approximate value, inactive lane, barrier divergence), the run stopped at a fault of the witness thread at the finding's line (the line the fault request carries), and the fault is the claimed one (`same`). |
| `Check/Replay.lean` | `approxOps_udiv`, `approxOps_denormal`, `unknownLoads_load` | The replay's primitives give poison for a `udiv` of 32 bits whose dividend is in `[2^32 - 128, 2^32)` and for an fp32 operation with a denormal operand, where the primitive itself does not fault; after a dropped store, a private load that does not fault gives poison of its type. |
| `Check/Replay.lean` | `unknown_freeze`, `unknown_approx`, `unknownHook_mono` | In the replay's program (`unknowns`) a `freeze` gives its operand unchanged (poison stays poison, an unknown value, never a choice) and an approximate instruction gives poison of its type whatever its operands; once a rewritten instruction gave poison, the evaluator hook says so for the rest of the run (the thread `chose`, so no poison use is confirmed on it). |
| `Check/Race.lean` | `hb_char`, `noBarB_spec`, `racy_unordered`, `judge_confirmed` | In a replayed run with no fences and relaxed atomics only, happens-before (program order and threadgroup barriers, transitively closed) relates two items only when the first comes first, both are of one threadgroup, and they are of one thread or a barrier of that threadgroup fired between them; `racyB` (two accesses touching a byte, one writing, not both atomic, of two threadgroups in device memory or of two SIMD groups of one threadgroup with no barrier between) implies neither happens before the other; the race judge confirms only such a pair, one access the witness's at the claimed line and allocation, two plain writes only when each is its thread's last write of the byte and the bytes differ. |
| `Check/Relaxed.lean` | `hb_fwd`, `eco_fwd`, `coherent`, `atomicity`, `hb_relaxed`, `judge_relaxed` | In a model of MSL's atomics on the replayed run (reads-from the last write, modification order in run order, synchronises-with from release to acquire atomics and fences, barrier order), happens-before and the coherence order go forward in the run, so the run is coherent and read-modify-writes are atomic; with no fence and relaxed atomics only, happens-before is `Race.HB`, so a race the judge confirms is a data race of the model. |
| `Check/Replay.lean` | `judgeRace_refuted` | A race claim is refuted only from an exact, complete run of the witness's threadgroup alone that is evidence for every schedule (`everyText`: no atomic, fence, note or unknown value, lawful memory, `tableExclB`) and in which the judge finds no unordered conflict with the claimed access. |
| `Check/AccessList.lean` | `items_of_zipAll`, `move_step`, `loop_adds`, `items_loop` | The items the race judge reads are the scheduler's: for a threadgroup run from `Group.start` whose trace did not fill up, `Race.items` of the final (or stopped) state's trace and log is exactly what the run's moves did, in order: each answered load, store and atomic as its request names it (threadgroup, thread, line, bytes, size, write, atomic, stored bytes) and each barrier firing; a faulting or refused move adds nothing. |
| `Check/Replay.lean` | `judgeRace_confirmed`, `judgeBarrier_confirmed`, `judgeSimdBarrier_confirmed`, `judgeTexRace_confirmed`, `judgeMisaligned_confirmed`, `judgeTensorScope_confirmed`, `judgeTensorUniform_confirmed`, `judgeDiff_confirmed` | A race finding is confirmed only from a run with no value choice and no store the replay drops gone past (`knownValues`) whose items `Race.judge` confirms; barrier divergence only when the scheduler fired a barrier while the witness threadgroup's threads waited at two sites, one the claimed line, under `knownValues`; SIMD-group barrier divergence only when the witness lane waited at a `simdgroup_barrier` at the claimed line while another lane of its SIMD group was at a different collective site, a threadgroup barrier, or already returned, under `knownValues`; an intra-threadgroup texture race only when `knownValues` holds, no atomics/fences/spins/`simdgroup_barrier` ran in the witness threadgroup, and two recorded in-bounds texture accesses conflict on the claimed texel in the same `mem_texture` epoch (`texConflict`) with one being the witness thread's access at the claimed line; a misaligned access only when the witness thread made an access at the line whose address is not a multiple of the align, under `knownValues`; a `tensor-op-scope` mismatch only when the witness thread reached the claimed `run` line with the claimed SIMD-group counts under `knownValues`; a `tensor-op-uniform` violation only when the witness thread entered the claimed `run` line while another live thread of its execution scope waited elsewhere under `knownValues`; an inactive-lane or never-written value only when two runs that give it all zero and all one bits both finish with no unknown value at all (`valueChoices`) and leave different device memory. |
| `Check/Replay.lean` | `aliasLoc_view`, `aliasLoc_out`, `aliasMem_load`, `slotAt_load` | Views of one `MTLBuffer` (views with logical lengths, one buffer bound in two address spaces) share its bytes: an access in a view's bounds is made at its offset in the allocation that holds them, so what one view writes the others read; an access outside the view's bounds stays the view's (it faults with the view's bounds); every access of the replay's shared memory goes through that map. A load the replay makes as usual that touches the 8 bytes of a pointer the host stored (an argument buffer) is a load of a pointer at their first byte. |
| `Check/GpuAddr.lean` | `gaPtr_raw`, `gaAddr_some` | An access through a raw GPU address is moved only when the address lies in a recorded `MTLBuffer` range, to that range's allocation at the address minus the range's start; `ptrtoint` gives a raw address (the GPU's), never the replay's own encoding of a pointer into an allocation. |
| `Check/PoisonBranch.lean` | `step_pure`, `joinLeaf_self`, `joinLeaf_cases`, `joinLanes_get`, `join_cases` | A step of an instruction `pureOp` takes makes no event but a fault and leaves the memory, function, callers and call depth as they were; a value two paths' registers join to is their common value, or poison or undef, lane by lane in a vector; a scalar joined with itself is itself. |
| `Check/Replay.lean` | `judgeStale_confirmed`, `mmaUnknown_elems`, `judgeNonResident_confirmed`, `judgeNonResident_refuted`, `proveCycleLoop_confirmed`, `proveCycleReplay_confirmed` | A stale-tensor use is confirmed only from two runs that are both evidence, of which the first read slack at the line, leaving different bytes in the tensors' storage; a `simdgroup_matrix` product's two elements are poison whatever they were, the vector's other lanes kept. `judgeNonResident` confirms only when the witness thread is in bounds and reached a non-resident GPU-address access at the claimed line with `knownValues`, and refutes only when every thread returned without value choices (`everyText`) and no non-resident access occurred; `proveCycleLoop` and `proveCycleReplay` confirm `infinite-loop` only when the replayed loop returns to an identical state `(fn, pc, regs, pm)` after at least one step with zero side effects and no value choices (`knownValues`). |
| `Check/Texture.lean` | `texel_known`, `exactLanes_uint`, `access_write`, `answer_none` | In the replay a texel read is a known value only when the bytes it loaded are all initialised and still the bytes its buffer held at the launch's start, and then an unsigned texel's lanes are its little-endian channels; a texture write answers no value and no unknown one (it changes no memory the replay reads); events without a texture or sampler handle are answered as before. |

### Verdict rules

| File | Theorem | Statement |
|---|---|---|
| `Verdict/Guards.lean` | `violation_suspect`, `violation_apple`, `violation_rule`, `violation_unknown_source`, `decideTier_rank`, `gate_rank`, `hwGate_rank`, `hwGate_tested`, `hwGate_untested_measured`, `hwGate_untested_measured_evidence`, `hwGate_unmeasured`, `known_mem` | The tier guard (`findings.tier_violation`) passes every SUSPECT finding, fails every CONFIRMED/DEFINITE one about Apple code or from a producer without a rule, and is otherwise its producer's rule; neither the guard, the preview gate, nor the hardware build gate (`findings.cap_untested`) ever makes a tier stronger. On a tested build `hwGate` leaves every finding unchanged; on an untested build it caps CONFIRMED/DEFINITE findings resting on `usesMeasuredEvidence` (`measuredRules` in `Verdict/RuleIds.lean`, `measuredRules_subset`, plus hardware-model-dependent sources `diffexec`, `fuzz`, `op-cpu-check` and `measured`/`math_tables` tags) at SUSPECT and leaves specification-only rules untouched. A known-bug label is an entry of the table it is matched against (Lean's entries and the request's), and nothing that decides a tier reads that table. |
| `Verdict/Guards.lean` | `sem_oob_inside`, `diffexec_pass`, `gpu_validation_pass`, `gpu_nondeterminism_pass`, `hazard_pass`, `launch_pass`, `gridLosses_wrap` | What a passing finding rests on: an interpreter DEFINITE OOB access inside its live allocation fails; a CONFIRMED stage-D mismatch has the exact path without caps, the format signature without a blocking cap, or a confirmed merged-load model; stage A's CONFIRMED needs exact inputs and a message (OOB) or a differing buffer (race); a dispatch race needs an M4-observed unordered relation and conflicting bytes; a grid-axis-wrap DEFINITE needs a recorded grid axis of at least 2^32 threads on which fewer threadgroups execute than are launched, the two counts it reports. |
| `Verdict/Diffexec.lean` | `signature_far`, `signature_near`, `sig_real`, `decide_confirmed`, `misConfirmed_matches` | Stage D's decision: the format signature means the GPU's bits are more than 1/8 off read in the output's format and a nonzero value near the expected one read in the other format; such an element is a real mismatch; CONFIRMED rests on one of the three conditions above. |
| `Verdict/StageA.lean` | `validation_confirmed`, `nondet_confirmed` | Stage A's CONFIRMED: an OOB report about this kernel, on exact inputs, not late, after a sure replay, and not by GPU address in a kernel that may form pointers; a nondeterministic race on exact inputs without atomics, pointer fixups or OOB reports. |
| `Verdict/AirFacts.lean` | `atomicsOf_false`, `nondet_atomics_free` | The premises verdictcheck reads from the kernel's AIR itself: "no atomics" means no atomic instruction, no atomic or system-coherent intrinsic and no call to code outside the module (unknown code is never "no atomics"); a CONFIRMED nondeterministic race rests on that scan of the `.ll` file. |
| `Verdict/StageD.lean` | `exact_element`, `caps_nil`, `atomics_cap_blocks`, `found_confirmed`, `found_exact` | Stage D's comparison of bytes, read from files: an exact mismatch is an element whose written bytes are all exact and deterministic and differ; no cap means a module known to be atomics-free, no pointer fixup, no tainted branch or address, no stopped thread and no tensor operation; a CONFIRMED finding rests on the atomics-free module (or, on the approximate path, a confirmed merged-load model); `gpu-interp-mismatch` needs no cap and every threadgroup run. |
| `Verdict/Replays.lean` | `triage_confirmed`, `fill_observed`, `live_confirmed` | The replays' premises: the validation triage confirms only on exact inputs after a sure replay with a matching report about this kernel at the claimed offset; the neighbour fill observes only past the end of a fully known MTLBuffer after its four runs; a live report is CONFIRMED only as the run's first, an out-of-bounds kind, not Apple code and one code under its kernel name. |
| `Verdict/BuildFail.lean` | `build_fail_definite_requires_non_apple_and_exit`, `build_fail_recovered_is_suspect` | A `DEFINITE` kernel build-failure verdict requires a non-Apple library/caller, a non-zero program exit, and an exit stderr matching the recorded build failure; a recovered feature probe (`exit_code = 0`) is always `SUSPECT`. |
| `Verdict/Observed.lean` | `failing_nil`, `confirmed_all`, `gpu_error_confirmed`, `large_stride_confirmed`, `large_tensor_confirmed`, `ggml_confirmed`, `harness_confirmed`, `call_order_confirmed`, `non_interference_confirmed`, `layout_replay_confirmed`, `random_invariant_confirmed`, `ggml_exact_confirmed` | A CONFIRMED from GPU observations alone holds every condition of its producer's rule (note: these theorems prove that the executable decider enforces every condition of its checklist, not that the checklist itself is physically sufficient for hardware soundness): a GPU-only error is library-internal 3/3, absent on the CPU and reproduced in a fresh process; a large-stride trigger is wrong past the 32-bit limit, its control exact below it, wrong again in a fresh process; a large-tensor test fails 3/3 on the GPU and passes on the CPU; a ggml outcome is a reported kind, the same on a re-run at the same location (Lean's, from the records), with an `ok` control for a case Lean reads as large-offset from its spec; a target-harness mismatch is an exact comparison on finite inputs reproduced 3/3 on the GPU and in a fresh process while CPU passes; a call-order mismatch (`op(pA); op(pB)` vs solo `op(pB)`) is non-atomic on finite inputs, 3/3 consistent, solo consistent, CPU sequence clean, and reproduced by a two-call repro in a fresh process; recorded-op outside-view non-interference and contiguous-copy layout mismatches are 3/3 consistent with A/B/A/B stability and fresh-process reproduction (and exact-op, finite inputs for layout replay); random-op invariant violations use only the four exact non-statistical invariants (`range`, `permutation`, `zero-support`, `same-seed`) with 3/3 GPU failure, CPU pass, and fresh-process reproduction; ggml exact-design and strided-vs-contiguous mismatches require an order-independent exact op, bounded integer fill, exact CPU consistency, non-zero exact diff, 3/3 reproduction, and fresh-process reproduction. |
| `Verdict/FuzzGate.lean` | `rule_confirmed` | A fuzz value finding the gate confirms has a hard (or documented-tie) mismatch reproduced 3/3, a CPU backend that passes (or, under half-precision arbitration, a float32 CPU path that passes an exact design), a fresh-process repro, and an element `fuzzcheck` confirms wrong on the GPU and within the bound on the CPU. |
| `Verdict/Lint.lean` | `findings_sound`, `findings_eq_pred` | The float-CAS lint's DEFINITE: each finding is an equality `fcmp` at its line, on the result of a `float` compare-exchange call at its CAS line, tested by a conditional branch of the same function. |
| `Verdict/SentinelLint.lean` | `ofFunction_sound` | Every identity-sentinel lead emitted by `ofFunction` corresponds to a max/min reduction call in the function whose reported `(dir, fkind, bits)` satisfies `isFiniteSentinelBits`. |
| `Verdict/KernelIdentity.lean` | `match_is_clean`, `lazy_never_definite`, `ambiguous_never_definite`, `definite_sound` | A matching pipeline source is always `clean`; lazy evaluation (`mx.fast.metal_kernel`) and ambiguous brackets are never `DEFINITE`; a `DEFINITE` `kernel-identity-mismatch` requires non-empty non-matching sources, non-Apple code, eager execution, an unambiguous bracket, and exactly one dispatch in the call. |
| `Verdict/Select.lean` | `gridLossAxes_pass`, `merge_strongest`, `mergeNew_won`, `capStrong_rank`, `multiFill_definite` | The candidates and selections Lean makes: every grid-loss candidate is a loss the tier guard recomputes (fewer threadgroups run than launched); a merge keeps, for every finding, one of its key at least as strong; a stage-D finding replaces only weaker ones of its key; a cap never raises a tier and leaves no CONFIRMED or DEFINITE where it applies; a DEFINITE survives the multi-fill re-runs only when each ran and saw it DEFINITE. |
| `Verdict/Seal.lean` | `verifySeals_ok`, `verifySeals_empty_rejects`, `verifySeals_confirmed_needs_confirmed` | The verdict seal log (`AIRLEAN_SEAL_LOG`, `verdictcheck` `verify_seals`): when verification succeeds, every CONFIRMED/DEFINITE finding in the report has a matching seal record written by an authorized Lean decider of its producer, of the same kind, at least as strong a tier, and matching kernel and AIR line when recorded; an empty seal log rejects any strong finding, and a CONFIRMED finding requires a CONFIRMED seal record. |
| `Verdict/Trust.lean` | `forFinding_decider_nonempty`, `forFinding_theorems_nonempty` | Every finding's `details.trust` record names a non-empty Lean decider and at least one proved theorem (`verdictcheck` `op = "trust"`). |
| `Rec/DeciderCert.lean` | `fuzzVerdict_verified_iff`, `observedVerdict_verified_iff`, `tierAllowed_iff`, `checkFuzz_verified`, `checkObserved_verified`, `checkApiPure_verified`, `checkHazard_verified`, `checkOverflowPure_verified` | Decider certificate verification (`airlean verify` for `fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, `overflowcheck`): `tierAllowed` requires explicit `"definite"` or `"confirmed"`; each decider's verifier passes (`.verified`) only when the underlying Lean decider condition holds (and `checkOverflowPure` additionally requires `air_sha256` to match `Sha256.hash airBytes`, AIR parsing, and kernel lowering). |
| `Rec/Cert.lean` | `inputBindingOk_sound`, `tierFieldOk_v2_sound`, `metallibBitcodeRequiredOk_v2_sound`, `extentEntryDiffer_v2_missing` | Witness certificate binding provenance (schema v2): every input entry must match recorded `index`, explicit `buffer_id`, and `length` (`inputBindingOk_sound`), `finding.tier` must explicitly name `"definite"` or `"confirmed"` (`tierFieldOk_v2_sound`), every v2 metallib certificate must bind a non-empty `bitcode_sha256` (`metallibBitcodeRequiredOk_v2_sound`), and omitting `"extent"` when the recording records a tensor extent fails closed (`extentEntryDiffer_v2_missing`). |
| `Rec/Sha256Proof.lean` | `ch_eq`, `maj_eq`, `rotr_spec`, `word_big_endian`, `toBytes_size`, `finish_size`, `hash_size`, `hexDigit_valid`, `block_eq_compressWords`, `nist_empty_block`, `nist_abc_block`, `nist_448bit_blocks`, `nist_896bit_blocks` | Verification of `Rec/Sha256.lean`: proves FIPS 180-4 round identities (`Ch`, `Maj`, 32-bit `rotr`), big-endian word packing, 32-byte digest length and lowercase hex-digit invariants, and kernel-checked NIST FIPS 180-4 compression vectors on `Sha256.rounds` / `Sha256.block`. |
| `Rec/Blobs.lean` | `unshuffle4_shuffle4` | The 4-byte transpose codec (`shuffle4`/`unshuffle4`) used by `.blobs` storage is a lossless involution on every byte array. |

### Inter-dispatch ordering and the Metal API

| File | Theorem | Statement |
|---|---|---|
| `CmdOrder.lean` | `checker_complete`, `tracked_closure`, `ordered_complete`, `definite_sound`, `m4BarrierBetween_single`, `m4BarrierBetween_trans`, `m4Direct_ordered`, `texBarrier_scope_ordered`, `texBarrier_bufferScope_insufficient` | The ordering rules `hazardcheck` decides with find every ordering the program sets up with fences, events, MLX fence kernels, tracked resources, host synchronisation, texture-scoped barriers (`MTLBarrierScopeTextures`), and stage-/position-/visibility-exact Metal 4 barriers and fences, in either direction, under the hypotheses listed below; so a pair whose verdict is "unordered" is ordered by nothing, even through completions only the recorder saw. |
| `HeapAlias.lean` | `aliasOverlap_exact_sound`, `aliasOverlap_disjoint_none`, `aliasRaceTier_sound` | Physical-memory aliasing across distinct `MTLBuffer` objects on a shared `MTLHeap` (placement offsets and `makeAliasable` reuse): exact overlap maps aligned relative byte offsets to the same physical address, disjoint ranges never alias, and `DEFINITE` aliased races require exact overlap, an unordered verdict, and a differing witness byte in a measured relation. |
| `ApiRules.lean` | `definite_sound` | A DEFINITE `use-after-free` (`uafTier`) is one: the buffer was freed while a command buffer with unretained references that runs and whose work reads or writes the buffer had not finished, and whatever the program learnt by then (event values, completions), some execution consistent with that and with the recording runs the command buffer's work after the free (`UseAfterFree`). |
| `ApiRules.lean` | `excluded_status`, `excluded_seen`, `excluded_signal`, `excluded_access` | The cases the rule makes SUSPECT or drops can lack such an execution: a status read that says done; a command buffer that is it or queued behind it seen done before the free; a signal in one of them that alone explains an event value the program waited for; a command buffer that only keeps the buffer bound (a stale binding, `useResource`) is no use at all. |
| `ApiRules.lean` | `concurrent_sound`, `residency_complete` | In the recorder's encoder lock protocol a "concurrent" event means two different threads inside the encoder's methods at once; with complete residency information (`resWhy`), every resource Metal made resident for a launch is one the recorder counted. |
| `ApiRulesCheck.lean` | `uafRows_sound`, `validationRows_sound` | Each row `lake exe apicheck` prints is the rule's verdict on the release and command buffer it names; each validation row is a curated message of its kind. |
| `CmdOrderFast.lean` | `ge_plus`, `closed_star`, `verdictFast_sound` | The verdict `hazardcheck` computes for a pair (edges from hash tables of the trace, a search accepted only once its result is checked closed) says "unordered" only when `CmdOrder.verdict` does. |
| `HazardRules.lean` | `race_definite`, `threads_definite`, `tgmem_definite`, `tgmem_suspect_works`, `gpu_error_confirmed`, `host_definite`, `unwritten_definite` | Each tier `hazardcheck` gives a dispatch-race, launch-limit, gpu-error, host-race or unwritten-read finding holds the observations its rule names; DEFINITE dispatch-race pairs are unordered and conflict on a byte known to differ, in a relation and direction measured on M4 (a named hypothesis). |
| `CmdOrderExact.lean` | `reach_sub`, `edge_ge`, `verdictFast_ordered` | On a trace with distinct ids and strictly ordered tracked groups (checked), every edge `hazardcheck` builds is a `GE` edge, so its "ordered" is `CmdOrder.verdict`'s too. |
| `HazardPairs.lean` | `quick_ordered`, `pairs_complete`, `hostTierW_fence`, `hostTierW_other` | `hazardcheck` reports every dispatch-race candidate pair (two operations on one buffer that may conflict) that `CmdOrder.verdict` does not order; the host-race finding on an MLX fence word is dropped and every other one keeps `hostTier`. |
| `HazardConflict.lean` | `conflict_definite`, `stepT_eq`, `scan_eq` | A DEFINITE conflict between two access sets (`hazardcheck` `conflict`) comes from two known access sets and names at least one witness byte; each witness backs its direction on those sets (`Byte.backs`, the byte `raceTier` checks again). The scan by mask classes (a table of the 729 combinations of the six access masks) is the per-byte scan over `Byte` records. |
| `HazardWalk.lean` | `walk_sound` | A reader the unwritten-read walk (`hazardcheck` `unwritten_walk`) returns comes after no committed operation that may write the buffer. |
| `HazardBind.lean` | `mayWrite_false`, `raceMode_zero`, `fence_complete`, `outputs_spec`, `untaint_disjoint`, `cutOf_disjoint` | The binding facts `hazardcheck` reads from the dispatch lines and the AIR answer the weaker way when unknown: a binding read as never written has a line and AIR facts that declare it read-only at every index it is bound at (the may-write edges of the ordering); one read as never accessed is bound only at undeclared or unused indices and is no pointer target; every launch of an MLX fence kernel is one; an output of a custom kernel is a declared, not read-only binding of a launch whose kernel forms no pointers, bound once; a GPU copy made exact keeps only bytes outside every MTLBuffer an unordered dispatch may write, and every such dispatch is known. |
| `KernelExtent.lean` | `rows_sound` | An extent of an `mx.fast.metal_kernel` array `hazardcheck` gives a binding ("kernel-arg", which makes the bytes outside it stale for stage B) starts at the binding's offset, is not empty, ends within its MTLBuffer, replaces no extent, and its length is the size every call the launch can come from gave the parameter the kernel's source declares at that index. |
| `HazardCaps.lean` | `capTier_strong`, `raceConfirm_confirmed`, `launchConfirm_confirmed` | A DEFINITE or CONFIRMED tier left by the caps comes from a run that read no generated bytes and, for a kind that rests on the ordering, a process without a gap in its events; a race is CONFIRMED only from DEFINITE by a replay that differed from a stable serialised result, and a launch-limit only by a sentinel replay that changed nothing while its control changed something. |
| `HazardWhy.lean` | `raceWhy_holds`, `raceWhy_some`, `hostWhy_holds`, `hostWhy_some` | The reason `hazardcheck` gives for a SUSPECT dispatch race or host race is true of the data the tier was decided on, and a SUSPECT pair with a byte that backs a direction, or a SUSPECT exact host conflict, always gets one. |
| `CmdOrderFastComplete.lean` | `verdictFast_eq`, `edge_ge`, `fwd_iff`, `bwd_iff`, `keysUnique_of` | A verdict `hazardcheck`'s `verdictFast` returns is `CmdOrder.verdict` (given `trackedOk` and no repeated command buffer or encoder id, both checked before asking): every built edge is one `GE` edge, and a checked search holds exactly the reachable nodes. |

### Numerics: error bounds, fuzz, NaN and precision

| File | Theorem | Statement |
|---|---|---|
| `ErrorBounds.lean` | `tree_bound`, `sum_python`, `dot_python`, `var_bound`, `std_of_var`, `softmax_bound` | In a round-to-nearest model, a sum in any order is within `(n - 1) u Σ\|x\|` for every `n`; the fuzzer's sum, matmul and variance bounds cover the proved errors (conditions below). |
| `FormatBounds.lean` | `add_operand_mag`, `inf_accept`, `dot_any`, `norm2_bound`, `rel_step`, `affine_chunk`, `tree_abs` | The same model's overflow condition (no partial sum overflows while `(1 + (n - 1) u)(1 + w) Σ\|x\| ≤ M`), dot products of any length, the 2-norm, and affine quantized matmul; the fuzzer's overflow masks and its sum, mean, cumsum, matmul, conv, norm and quantized-matmul bounds follow them. |
| `KernelBounds.lean` | `ev_scale`, `rs_sound`, `rescaled_bound`, `rescaled_range`, `add_ge`, `softmax_rescaled`, `rsqrt_rel`, `mul_err`, `addmm_bound` | Sums of exponentials rescaled whenever the running maximum grows (MLX's looped softmax / logsumexp), inverse square roots (RMS and layer norm) and `alpha A B + beta C`; the fuzzer's softmax, log_softmax, logsumexp, rms_norm, layer_norm and addmm bounds follow them. |
| `Bounds/FuzzSound.lean` | `sumBound_sound`, `meanBound_sound`, `ovfBound_sound`, `ovfBound_fma_sound`, `dotBound_sound`, `maskedBound_sound`, `qmmBound_sound`, `addmmBound_sound`, `norm2Rel_sound`, `rsqrtRel_sound`, `varBound_sound`, `varOvf_sound`, `rescaled_sound`, `softmax_crude`, `softmaxBound_sound` | The theorems above restated with the definitions of `Bounds/Fuzz.lean` as their bounds; `airlean/fuzz/bounds_gen.py`, generated from those definitions, computes every tolerance and overflow mask the fuzzer's sum, mean, cumsum, scatter-add, matmul, conv, quantized-matmul, addmm, norm, variance and softmax checks use. |
| `Fuzz/Num.lean` | `expEncl_sound`, `sqrtCheck_sound`, `tail` | The fuzz check's exact numbers: the rounded-interval run of the exponential series holds every partial sum past some point (hence the limit, `exp x`); a checked square-root enclosure holds the root. |
| `Fuzz/Bounds.lean` | `dotB_sound`, `sumB_sound`, `meanB_sound`, `addmmB_sound` | The bounds the fuzz check holds a GPU element to are those of `FormatBounds.dot_any`, `ErrorBounds.sum_python`, `ErrorBounds.mean_bound` (accumulator the output type) and `KernelBounds.addmm_bound`, as functions of `K`, `u` and `Σ\|a b\|`. |
| `Fuzz/Flush.lean` | `treeU`, `totalU`, `gUp_ge`, `dotU_sound`, `sumU_sound`, `meanU_sound` | With underflow (each rounding relative or off by at most `η`, the flush threshold or the subnormal spacing), any evaluation order of `n` terms is within `(n - 1) u P + (n - 1) η (1 + 2u)^(n - 1)` of the leaves; the fuzz check's dot (`mm`), sum and mean bounds plus `Check.flushB` hold, with terms a flushing format drops counted whole. |
| `Fuzz/Check.lean` | `judge_num_sound`, `logCheck_sound` | A fuzz element `fuzzcheck` confirms is farther than the bound from every exact value of every accepted input variant; a log enclosure it accepts is bracketed by checked exponential enclosures. |
| `Fuzz/ValueMove.lean` | `decideExact_confirmed_ne`, `decideIntList_confirmed_not_mem` | Generic exact deciders for value-movement, indexing, shape, comparison, uint, in-place, search, and order ops: any `confirmed` GPU value disagrees with every accepted exact variant (including FTZ subnormal variants on flushing formats). |
| `Fuzz/SpecialVal.lean` | `special_confirmed_ne` | Documented IEEE 754-2019 and per-library NaN/Inf conventions for `fuzzcheck` (`--oracle special`): confirms only violations of documented rules and leaves undocumented or library-varying edge cases `unchecked`. |
| `Fuzz/Series.lean` | `gtail`, `gRun_sound`, `gEncl_sound`, `trOk_sound`, `trEncl_sound` | A series whose term ratios stay at most `1/2` in magnitude from some index on has its tail bounded by twice the next term; the rounded-interval run holds every partial sum past some point, hence the limit; the Taylor series of `sin`, `cos`, `sinh`, `cosh` qualify. |
| `Fuzz/Special.lean` | `gincOk_sound`, `gincS_sound` | The series of the regularized incomplete gamma function, `Σ x^k / ((a+1)···(a+k))`, is enclosed once `2x ≤ a + k + 1`. |
| `Fuzz/More.lean` | `em1Ok_sound`, `em1S_sound` | The `expm1` Taylor series is soundly enclosed by `gEncl_sound` once `em1Ok` holds. |
| `Fuzz/OpsExt.lean` | `ivPlus_mem`, `ivNeg_mem`, `ivCmul_mem`, `ivSub_mem`, `ivInv_mem`, `ivDiv_mem`, `asinCheck_sound`, `acosCheck_sound`, `atanCheck_sound`, `asinhCheck_sound`, `acoshCheck_sound`, `atanhCheck_sound`, `roundEven_near` | Soundness of interval arithmetic (`+`, `-`, `*`, `/`), certified inverse-monotone checks (`arcsin`, `arccos`, `arctan`, `arcsinh`, `arccosh`, `arctanh`), and half-to-even rational rounding for extended `fuzzcheck` ops. |
| `Nan/Ieee.lean` | `add_fin0`, `sub_fin0`, `mul_fin0`, `fma_fin0`, `roundTo_fin0`, `ofInt_fin0`, `div_nan`, `div_inf`, `rem_nan`, `sqrt_nan`, `pack_nan`, `unpack_pack` | In the IEEE specification (`Sem/FloatSpec.lean`), `+`, `-`, `*`, fused multiply-add, narrowing and integer conversion of zero or finite operands give a zero or finite value (an infinity only when `pack` overflows the exponent); a NaN quotient is `0/0`, an infinite quotient has a zero divisor, `frem` is NaN only for a zero divisor, a square root only of a negative value; `pack` writes NaN bits only for NaN. |
| `Nan/Birth.lean` | `lane_cls`, `birth_impossible`, `birth_cause` | `nancheck` classifies an interpreter value as `FloatSpec.unpack` does; when it refuses a NaN made at an instruction from finite operands, no IEEE execution on the values the operands stand for (flushed or not) has NaN bits; a cause it names holds of every IEEE execution showing the result. |
| `Nan/Origin.lean` | `origin_named`, `judge_clean`, `judge_output` | The launch `nancheck` names the NaN/Inf origin is the first in recording order with clean inputs (every readable binding typed, exact and free of NaN/Inf) and an output whose first changed element is NaN or infinite in its format. |
| `Nan/Precision.lean` | `site_reported`, `site_exact`, `loses_iff` | A precision-loss site is reported only when it crossed, at least a quarter of its executions lost `k` bits, and its worst crossing, recomputed, loses the reported bits while no operand loses `k`. An exact witness is the operation's exact value on exact operand shadows, and the result loses `k` bits against it (`loses_iff`: `|x - s| ≥ 2^(ulpExp(s) - p + k)`, decided in `Rat`). |

### 32-bit index overflow

| File | Theorem | Statement |
|---|---|---|
| `Overflow/Check.lean` | `inv_sound`, `clean_sound`, `fx_eq`, `acc_exact` | 32-bit index overflow: if `checkProg` accepts the interval invariant and `cleanOK` the clean register set, every reachable state of the lowered kernel satisfies the invariant, every clean register holds its exact value, and at an access `overflowcheck` calls clean the 64-bit offset the IR uses is the exact offset: no narrow index on its computation wrapped. |
| `Overflow/Run.lean` | `run_sound` | Every wrap a thread run reports is a reachable state of the model at that access whose 64-bit IR offset differs from the exact offset. |
| `Overflow/RunNI.lean` | `run_ni`, `definite_sound` | An untainted wrap of a thread run is found again with any other in-range values of the loaded data; a wrap `definiteWrap` accepts (untainted, inside `cap`, no `nsw`/`nuw`) is reached for every such value. |
| `Overflow/LowerProof.lean` | `binInt_spec`, `anch_spec`, `aop_rep`, `ring_nsw`, `ring_nuw`, `Execs.reach` | The model instructions the lowering emits for an integer binary instruction turn registers that represent the IR operands (mod `2^w`) into one that represents the defined `IntSpec` result; across `add`/`sub`/`mul nsw` (`nuw`) the exact value stays the IR's signed (unsigned) value. |
| `Overflow/LowerSpec.lean` | `gepWith_spec`, `gepIdx_spec`, `gepScale_spec`, `ofModule_resolve`, `castRV_spec`, `cmp_eval`, `nz_eval`, `selectRV_int`, `selectRV_ptr`, `minmax_spec`, `value_int`, `value_undef`, `dataVal_spec`, `applyMoves_get`, `applyMoves_other` | The other constructs of the overflow lowering in the same form: a `getelementptr` into a kernel buffer adds `Sem.Layout`'s `gepOffset` (mod `2^64`); `zext`/`sext`/`trunc`/`bitcast` represent `IntSpec`'s casts; the conditions built for `icmp` and `i1` values evaluate to `IntSpec.icmp`; `select`, `min`/`max` calls, integer constants and opaque values (`undef`, loaded data: a havoc that can take the IR's value, within `±2^40` when wider than 40 bits) represent the IR's value; phi moves are parallel. |
| `Overflow/Inline.lean` | `inlineCalls_zero_depth`, `inlineCalls_preserves_kernels`, `inlineCalls_preserves_globals`, `inlineCalls_other_fn` | Bounded interprocedural helper inlining for `overflowcheck`: zero depth is the identity, kernel metadata and module globals are preserved unchanged, and non-target functions are untouched. |

### Bit-vector validity and prove mode

| File | Theorem | Statement |
|---|---|---|
| `Symb/Encode.lean` | `holds_of_verify`, `holds_of_check`, `holds_of_unsat`, `Node.constraint_ok` | If Lean's LRAT checker accepts a proof for the CNF of the encoding of a bit-vector formula (`Symb/Formula.lean`, SMT-LIB semantics), the formula's goal holds for every value of its inputs. |
| `Symb/Simp.lean`, `Symb/Poly.lean` | `holds_of_check_simp`, `holds_of_unsat_simp`, `Node.rule_ok`, `SState.polyRep_ok`, `Poly.eval_norm` | The same for the encoding after word-level simplification (constant folding, local identities, merging equal nodes, ring normal forms of `add`/`sub`/`mul`/`neg`): what `symbcheck` checks. |
| `Symb/Narrow.lean` | `narrow_add`, `narrow_mul`, `narrow_shl`, `narrow_udiv`, `narrow_urem`, `narrow_ult`, `narrow_ule`, `narrow_eq`, `ult_of_lt_pow`, `udiv_twoPow`, `urem_twoPow` | An operation on values below `2^a` and `2^b` computed at the width its result needs (`a + b` bits for a product, `max a b + 1` for a sum, ...) and zero-extended has the wide operation's value, and division by `2^j` is a shift: the rewrites of stage C's term builder (`bv._narrow`). |
| `Symb/DivFact.lean` | `Prog.holds_of_withDivFacts`, `Prog.holds_of_check_divFacts`, `Prog.addFact_sound`, `Prog.factors_ok`, `ceilDiv_le_of_le`, `mul_lt_of_lt_ceilDiv`, `Prog.addCeilFact_sound`, `Prog.addCeilMulFact_sound` | `x * y / m < y` when `x < m` and `0 < y`, plus ceil-division bounds `(x * y + m - 1) / m ≤ y` (when `x ≤ m`, `0 < m`) and `tg * m < a` (when `tg < (a + m - 1) / m`, `0 < m`), for quotients whose dividend is a product or `a + (m - 1)` no wider than the quotient (wraparound only shrinks the dividend/product): `symbcheck` appends these facts before simplifying, and a checked proof for the program with the facts gives the goal of the original program. |
| `Symb/Enum.lean` | `applyM_eq`, `nodeCol_eq`, `modP_eq`, `toWq_eq` | The search's solver evaluates rows with `Term.lean`'s `apply` (`Node.sem`'s meaning on `Nat`s): its per-node form with the powers of two computed once and no division where the value is already in range, and its loop over a column of rows with the operation known, compute the same values. |
| `Symb/SymEvalProof.lean`, `Symb/SymEvalAux.lean` | `concrete_sound_of_check`, `formula_sound`, `run_ok`, `sstep_ok`, `intOK_concrete`, `fltOK_concrete`, `gepOK_concrete` | If the formula the symbolic evaluator builds from the AIR for one thread (`SymEval.formula`) holds for every value of its inputs (a proof Lean's LRAT checker accepts), that thread, run by `Eval.step` with the interpreter's primitives (including private memory tracked by the `privOK_concrete` invariant), reaches the claimed fault (`oob-read`, `oob-write`, `div-by-zero`, `int-overflow` / `poisonUse`) for every answer of the rest of the launch to its unknown loads and collectives (including symbolic-offset GEP/shared loads & stores, vectors/aggregates, scalar symbolic private `alloca` slots, and helper calls) and every result of its approximate float instructions. |
| `Prove/Rewrite.lean` | `extract_extract`, `extract_zext`, `extract_concat_lo`, `extract_concat_hi`, `concat_extract`, `concat_ite`, `fshl_shifts`, `fshr_shifts` | The term rewrites prove mode applies when it builds a term keep its value: the bytes of a stored value read back are the value, bytes merged under one condition are the merged value, and `llvm.fshl`/`fshr` are two shifts and an or. |
| `Prove/Rewrite.lean` | `add_nsw_of`, `sub_nsw_of`, `add_nuw_of`, `sub_nuw_of`, `add_value`, `sub_value` | Prove mode's `nsw`/`nuw` obligation for `add` and `sub` (the operation one bit wider on extended operands gives the extended result) excludes the overflow, so the `IntSpec` result is the wrapped value, not poison. |
| `Prove/FloatBounds.lean` | `Opq.eval_lt`, `Opq.evalA_lt`, `u64_opq_eq` | Every opaque float/conversion operation (`Opq`) produces bit patterns strictly below `2 ^ o.width` (exact format width `k.bits` for floats, exact target width for `ftoi`/`fsatI`, `2` for comparisons/checks), so `SV.flt k` stores exact `k.bits`-wide terms that round-trip losslessly across memory store/load and `bitcast`. |
| `Prove/IntObl.lean` | `mul_value`, `shl_value`, `lshr_value`, `ashr_value`, `udiv_value`, `urem_value`, `sdiv_value`, `srem_value`, `fshl_nodes`, `fshr_nodes`, `minmax_ite`, `clampBits_eq`, `call_fshl`, `call_fshr`, `call_minmax`, `call_fma`, `call_expect`, `call_clamp`, `call_minmax3`, `call_air_abs`, `call_abs_diff`, `call_fltIntr1`, `call_fltIntr2`, `call_fltIntr3`, `call_convert_ff`, `call_convert_if`, `call_convert_fi`, `call_convert_ii`, `call_median3`, `call_rotate`, `call_llvm_abs`, `call_sat_arith`, `call_hadd`, `call_mul_hi`, `call_mad_hi`, `call_norm_fc` | Prove mode's other integer obligations (no overflow of the wider product, shift amount below the width, exact shifts and divisions, nonzero divisor, no `INT_MIN / -1`) make the `IntSpec` result the value of the node it builds; the interpreter's `fshl`/`fshr`/min-max/`fma`/`expect`/`clamp`/`minmax3`/`air.abs`/`abs_diff`/`median3`/`rotate`/`llvm.abs`/saturating add-sub/`hadd`/`rhadd`/`mul_hi`/`mad_hi`/`normalize_function_constant_predicate`, `air.convert[.sat].*`, and exact scalar float intrinsics are the nodes it builds. |
| `Prove/GroupLink.lean` | `Steps.trans`, `footprint_of_halt`, `load_run`, `store_run`, `next_step`, `next_load`, `next_store`, `next_barrier`, `next_done`, `go_lifetime`, `go_mem_zero`, `go_memset`, `go_memcpy_ss`, `go_memcpy_ps`, `go_memcpy_sp`, `go_coll_barrier`, `go_coll_simd`, `answer_ok`, `dec_int`, `enc_int`, `dec_flt`, `enc_flt` | The interpreter's threads in the threadgroup model: solo runs with footprints, a load or store as its byte steps, `GroupEval.next` one evaluator step at a time (including `llvm.lifetime.*` on shared pointers via `go_lifetime`, zero-length `memset`/`memcpy`/`memmove` via `go_mem_zero`, shared/mixed `memset`/`memcpy`/`memmove`, and `simdgroup_barrier` / SIMD-group collectives via `go_coll_barrier` and `go_coll_simd`), the codec on scalars as little-endian numbers. |
| `Prove/PrivSem.lean` | `priv_alloc_ok`, `priv_free_fold_ok`, `priv_lifetime_ok`, `ptrAddr_ok`, `pcmp_of_toAddr`, `priv_load_int`, `priv_load_flt`, `priv_store_int`, `priv_store_flt`, `priv_memset_ok`, `priv_memcpy_ok`, `priv_loadBytes_ok`, `priv_storeBytes_ok` | Thread-private `alloca` memory (`SPriv` vs `Concrete.Priv`): allocation, frame cleanup on return, private `llvm.lifetime.{start,end}`, pointer address comparison (`ptrAddr`/`Concrete.pcmp`), scalar private loads/stores, private `memset`/`memcpy`, and byte-array encoding/decoding across private and shared memory. |
| `Prove/CodecSem.lean` | `codecSize_ok`, `decodeBytes_ok_codec`, `encodeBytes_ok_codec` | Composite vector (`<N x T>`, including packed `<N x i1>`) and aggregate (struct/array) byte encoding and decoding in `Prove/Codec.lean` match `Sem.Layout.decode` and `Sem.Layout.encode` (`Concrete.codec`). |
| `Prove/SimdSem.lean` | `symCombine_ok`, `symCombine_sync` | Symbolic SIMD-group and quad-group collectives (`Prove/Simd.lean`: `simdgroup_barrier`, integer/float/vector reductions and prefix scans, votes/ballot/active-threads mask, `is_first`, broadcasts, shuffles, rotates, and fill ops) match `Sem.Group.collAll` (`Sem/Combine.lean`) on every active lane with `inactive = false` and `approx = false`. |
| `Prove/Prune.lean` | `prune_sound`, `prune_wf` | The formula prove mode checks (the goal's cone of the DAG, `var` nodes plain unknowns) is well formed, and its validity gives the goal under every consistent valuation of the DAG. |
| `Prove/DagSem.lean` | `evalV_cons`, `evalV_sub`, `node_val`, `bin_val`, `extract_val`, `concat_val`, `ite_val`, `all_val`, `eq_val`, `eqImm_val`, `addImm_val`, `opaque_val`, `inputByte_val`, `outByte_val` | Every term-builder step of prove mode extends the DAG and gives the value of its operation (rewrites, constant folding, hash-consing and an equality with a constant taken at a narrower width included), under the node values `Dag.evalV` gives for the bytes before and after the launch. |
| `Prove/ExecSem.lean` | `step_sim` | **One symbolic step is `Sem.Eval.step`**: when prove mode's step succeeds and its obligations hold, the interpreter's step on a thread its symbolic thread stands for goes to the same place with registers, call stack and private memory that agree (including vectors/aggregates, `extractelement`/`insertelement`/`shufflevector`/`extractvalue`/`insertvalue`, `alloca`, helper calls/returns, pointer `icmp`, symbolic `switch`, `memset`/`memcpy`/`memmove`, and shared-memory requests, SIMD-group collectives, barriers or returns). |
| `Prove/RunSem.lean` | `thread_sim`, `gatherSel_ok`, `selOf_ok`, `scatterStore_ok`, `ex_scatter`, `wcond_fold_ok`, `exploreSwitch_sim`, `privScatterStore_ok`, `mergePriv_ok`, `mergeStack_ok` | One thread's sub-round between synchronisation points: the path of `explore` whose condition holds is the model thread's solo run (scalar and vector/aggregate loads, gathers, constant stores, symbolic-offset scatter stores, private loads/stores, `memset`/`memcpy`/`memmove`, and symbolic `switch` forks), and the merged registers (including `.vec`/`.agg`), call stack, private memory, collective operands, bytes, write guards (`wcond`) and footprints are that path's; a gather's or scatter's per-element tests (`y = j - k` at the index's width, with wrap guard `j - k < 2 ^ aw`) hold uniquely for the element its offset accesses. |
| `Prove/RunSemVal.lean` | `indexOf_val`, `scaledOf_val`, `gatherBytes_ok` | A computed offset `indexOf` reads as `(k + ext(y)) * n` has that value; multi-byte `gatherBytes` selects the matching candidate's byte array. |
| `Prove/GroupSem.lean` | `runGroup_sim`, `runGroup_blocks`, `raceCheck_ok`, `symStart_ok`, `steps_to_xstar`, `combineTSum_ok`, `groupCollSpec_ok`, `fireCollGroup_ok`, `fireCollGroups_ok`, `runSubRound_sim`, `runEpochLoop_sim` | The symbolic threadgroup run is an instrumented phased run `Phases.Run` (resolving SIMD-group collective rounds per SIMD group inside each barrier interval, accumulating per-thread footprints across sub-rounds so `raceCheck` enforces `Phases.RaceFree` over the full barrier interval, every access in bounds), ending with every thread returned and the memory the symbolic final bytes describe; without barriers or collectives it splits into the threadgroups. |
| `Prove/Groups.lean` | `groupsFrom_runs`, `groupThreads_ok`, `memOK_dropTg` | Several threadgroups with barriers, collectives or threadgroup memory, run one after another (each from the device bytes the earlier ones left, its threadgroup memory unwritten), are each a phased run `Phases.Run` from the memory the one before left, every thread returning, the last leaving the memory the symbolic final bytes describe. |
| `Prove/CrossRace.lean` | `crossRace_disjoint`, `runFp_frame`, `runFp_access_bound`, `order_exec_det`, `grid_det_of_runFp` | `Ctx.crossRace` implies pairwise disjoint device footprints across threadgroups (`crossRace_disjoint`); `RunFp` satisfies a device-memory frame theorem (`runFp_frame`) and access bound (`runFp_access_bound`), so any permutation of threadgroups (`order_exec_det`) and any concurrent grid interleaving (`grid_det_of_runFp`, via `Grid.grid_seq_det` and `Grid.tg_det`) reach the same final device memory. |
| `Prove/SoundAux.lean` | `checkGoalArg_holds`, `sliced_goals_hold` | Each single or sliced goal checked with `Prog.withDivFacts` + `Prog.cnfS` + LRAT (`checkGoalArg`, `proveOKSlicedCore`) holds under every consistent valuation of the DAG (`Symb.Prog.holds_of_check_divFacts`). |
| `Prove/Sound.lean` | `prove_sound`, `prove_sound_sliced`, `prove_sound_order_indep`, `prove_sound_grid`, `symGoal_spec` | **Prove mode is sound**: when `proveCheck` answers PROVED (monolithic `proveOKSym` or parallel per-goal sliced `proveOKSliced`), on every input with the launch's fixed bytes that meets the `require`s, every complete execution of every threadgroup under any threadgroup permutation (`prove_sound_order_indep`) and any concurrent grid interleaving (`prove_sound_grid`, via `Grid.grid_seq_det`) has every thread return, ends with the symbolic final device memory, and meets the `ensure`s. |

### Coverage

| File | Theorem | Statement |
|---|---|---|
| `Coverage/Proofs.lean` | `full_iff`, `accounted`, `launches_eq`, `complete_iff` | A launch counts toward N ("every threadgroup analysed with exact inputs") exactly when the interpreter ran, the filters chose it, its own report has no stop or error, every threadgroup of its grid ran, its inputs were exact and the recorder kept its snapshots; every launch is on exactly one line of the coverage block (the lines add up to M); N = M exactly when every launch counts toward N. |
| `Coverage/Proofs.lean` | `look_gaps`, `gap_kept`, `tally_pos`, `apple_split`, `nothing_iff`, `below_zero`, `below_complete`, `below_mono` | Each "not analysed" reason is listed with the number of launches that have it, never 0, so no gap is dropped; the reasons stage A did not replay Apple code add up to its count; the count test of "none of the launches was analysed" means no launch got any analysis; `--require-coverage` is the exact fraction test (a complete run passes every threshold up to 1, a run below a threshold is below every larger one). |
| `Coverage/Run.lean` | `runFacts_sel`, `appleReplayed_replayed`, `runFacts_length`, `replayGap_empty` | The facts of the coverage block are computed from what the run gathered: a launch the filters chose is counted by what the interpreter did with it, one they left out is a gap for that reason; an Apple launch counts as replayed by stage A only when a stage A result of that launch ran on exact inputs. |

## Conditions the stage B run must meet

The concurrency theorems are about runs of a threadgroup model. A stage B run is evidence for
them only if it meets these conditions. The Lean finder (`Sem/Finder.lean`, its race detector
`Sem/RaceDet.lean`) and the reference interpreter (`tests/sem_ref/machine.py`, whose function
names are cited below) both implement them; the finder is tested against the interpreter
([leandiff.md](leandiff.md)), and the Lean scheduler is proved to produce executions of the model
for clean runs (`GroupSpec.loop_run`, "Threadgroup scheduler").

1. Race-check intervals run from barrier to barrier.
2. A barrier fires only when all unfinished threads wait at the same barrier; otherwise the run
   reports barrier divergence. A collective fires once every unfinished lane of its SIMD group
   is blocked, for the lanes waiting at it; when lanes wait at different collectives, the one
   first in reverse post-order fires (`Machine.run_tg`). The model covers only collectives that
   all unfinished lanes take part in; condition 3 says how the race check treats the others.
3. Every pair of distinct threads is checked against the access sets accumulated across
   collectives, except two lanes of one SIMD group whose accesses are separated by a collective
   or `simdgroup_barrier` that **both** took part in (`Machine._conflict` asks
   `TGState.sg_ordered`; `Machine.run_tg` records the lanes of each collective with
   `TGState.next_phase`). This check is `SimdPhases.PhaseRaceFree`, and `phased_det_sg` proves
   it sound when every collective is taken by all live lanes of its group. A collective that
   only some lanes execute (it sits in one arm of a branch, say) is outside the model; it orders
   the lanes that took part by A-SIMD's issue order and nobody else
   (`tests/test_sem_sync.py`).
   Other conflicts inside one SIMD group stay SUSPECT. Across a reconvergence point they are
   ordered under A-SIMD (`SimdOrder.before_ordered`), but the run executes the lanes one after
   another, so its values are not the lock-step values. In two arms of a branch they are
   unordered in the model (`SimdOrder.arms_both_orders`), but on the GPU the compiler fixes the
   order and the outcome is the same in every run ([apple-gpu.md](apple-gpu.md) 1.2), so a
   DEFINITE would promise nondeterminism the GPU does not show. `Machine.divergent_lines` says
   which kind the message describes; one store instruction executed by several lanes is SUSPECT
   for the same reason.
4. Its schedule is an execution of the model (`XStep`, or `Seq` per interval for
   `phased_seq_det`), and the threadgroup is non-empty (`K.ids ≠ []`; `Nodup` for the `Seq`
   corollary).
5. Benign-race labels (`BenignRaces.lean`; triage dismisses benign races, so a wrong label is a
   missed bug), each pinned by a test in `tests/test_regression_fp.py`:
   - a thread's record of a word keeps, per byte, the thread's own last value
     (`Machine.rec`; `recNew`, not `recOld`);
   - `flush_ww` sees every writer of the interval: a full record list
     (`max_records_per_word`) is SUSPECT, not benign;
   - `flush_ww` compares byte by byte, not whole masks;
   - a record of an earlier barrier interval is kept for other threadgroups when the thread's
     next access does not cover its bytes;
   - a race that is not benign is not counted as a repeat of a benign one at its line
     (`Machine._unbenign`);
   - identical bytes are benign only if no atomic of the run returned a value from shared memory
     (`Machine._same_msg`): such a value may differ in another schedule, and a load that precedes
     the write is not tainted (`_schedule_dependent`);
   - test-and-set: the loaded value has no use but the compare, the compare none but the
     branch, and the branch side holds only the store of a constant of the load's type to the
     same pointer (`compile._flag_reads`); only that load and that store are exempted
     (`Machine._flag_set`).

So the theorems directly cover **intervals in which threads communicate only through
threadgroup barriers, and lanes of one SIMD group also through collectives they all take part
in**. Other communication through memory inside one SIMD group relies on A-SIMD and is SUSPECT.

## Assumptions and gaps

The hypotheses below are facts about the hardware or Metal that no proof can give. Where one is
measured, [apple-gpu.md](apple-gpu.md) has the probe and the command to run it again.

- **A-MEM:** the hardware runs race-free programs sequentially consistently. Apple has not
  published a formal memory model for Metal, so this cannot be proved.
- **A-SIMD** (`Simd.ASimd`): the lanes of one SIMD group run in lock-step with reconvergence at
  the immediate post-dominator; the two arms of a branch run one after the other in an order the
  compiler chooses. Measured: a convergent store, then a load of a neighbour's value, inside a
  SIMD group is never stale; between SIMD groups it often is (apple-gpu.md 1.2,
  `execution.lockstep`).
- **A-CMD** (`CmdOrder.SpecE`): Metal orders GPU commands only through the constructs listed
  there: fences at encoder boundaries, events, tracked resources within a queue in queue order,
  host synchronisation followed by a commit or `setSignaledValue:`, serial encoders except
  between commands of one indirect-command-buffer execute call (`InCall`, measured by
  `hazards.ordering_icb`), and buffer-covering barriers. A fence also orders by queue order (an
  update in a command buffer enqueued or committed before the waiting one's). The values set on
  an event or MLX fence word rise over time, so a wait is released by the least value at or above
  the one it waits for.
- **A-OBS, A-REPORT, A-RETAIN, A-RES, A-ACCESS** (`ApiRules.lean`): the program learns that GPU
  work finished only through completions, event values and memory that kernels write for it;
  Metal reports a completion only once the status is Completed, in queue order; a retained
  command buffer keeps its buffers alive, and purging may wait for the GPU; every residency call
  has a selector with one of the residency words of `ApiRules.lean`; a kernel reads or writes an
  argument its AIR declares and does not mark unused. Details in "Metal API rules".
- **A-OBE** (`Progress.Step`): threadgroups are launched in index order, a resident threadgroup
  stays resident and keeps being scheduled while others spin, and at most `C` are resident.
  Measured on M4 Pro (apple-gpu.md 1.3): no give-up in waits for an earlier threadgroup, for the
  adjacent later one, or in spin locks over many threadgroups. `C` itself is not measured.
- **A-RLX** (`Check/Relaxed.lean`): Metal's atomics with `memory_order_relaxed` give atomicity
  and a modification order per location, and no happens-before (MSL §6.16.1; apple-gpu.md
  section 2 measured plain data published through a relaxed flag as observably stale).
- **A-REPLAY** (witness replay, `Check/Replay.lean`): the replay runs the witness threadgroup
  alone, so a store of another threadgroup that changes what it reads (in bounds: a race; out of
  bounds: dropped) is assumed not to happen before its reads. Within the threadgroup, a dropped
  store the run meets before the claimed fault makes every load unknown (in every thread, from
  the start), but one it does not meet (later in the replay's order) is assumed not to come first
  on the GPU: the claim is a fault reached before any undefined store, or one that rests on no
  loaded value. A dropped store changes memory, not registers. A lane of a vector operation is
  computed apart from the other lanes (the per-lane approximation rules). The two-run
  differential stores a NaN as computed: the GPU gives the canonical NaN at run time
  (apple-gpu.md 4.5), so a NaN that differs between the runs (it rests on the undefined value)
  has the evaluator's bits, and a folded one is the same in both runs.
- Atomics and barrier progress are covered only as described in "Atomics" and "Barrier progress
  and barrier divergence"; infinite executions of the data-race model are outside it.
- In the model, a collective inside a branch with inactive-but-unfinished lanes gets stuck.
- That the stage B run produces executions of these models is stated by the conditions above,
  proved for the Lean scheduler's clean runs (`GroupSpec.loop_run`) and otherwise tested
  (differential tests against the reference interpreter, bit-exact comparisons with the GPU in
  `tests/test_sem_gpu.py`).

## Support modules and per-finding trust records

- **Support and helper modules:** the library splits shared representations and I/O helpers
  into `Sem/Value.lean`, `IR/DataDep.lean`, `IR/ParseJson.lean`, `HazardBindRead.lean`,
  `Rec/Codec.lean`, `Rec/Metallib.lean`, `Rec/Views.lean`, `Verdict/Requests.lean`, and prove-mode
  auxiliaries `Prove/ExecSemAux.lean`, `Prove/RunSemAux.lean`, and `Prove/SoundAux.lean` (all
  covered by `AxiomAudit.lean`'s full-library axiom check).
- **Per-finding trust records** (`details.trust`, naming the Lean decider, proved theorems, and
  assumptions a CONFIRMED/DEFINITE finding rests on) are emitted by `verdictcheck`
  (`Verdict/Trust.lean`), attached by `findings.guard_tiers`, and embedded in certificates;
  `airlean verify` (`Rec/DeciderCert.lean`) re-verifies certificates for `fuzzcheck`, `observed`,
  `apicheck`, `hazardcheck`, and `overflowcheck` in addition to stage-B and launch-limit
  certificates.

## Not done

A finding that depends on one of these items is SUSPECT for now ("SUSPECT by design", second
table).

- **Monitor and finder pieces still tested only (not proved):** executable root/may-write tables
  (`taintDescs`, `taintRoots`, `FnInfo.regionWrites`), calls and frames, `MemSh` overlay mode
  (`ov = some _`), parallel-TG access-set log mode (`log = some _`), the race detector
  (`Sem/RaceDet.lean`, including its runtime `benign` race labels), and end-to-end induction over
  `mstep`. *(Already proved in `Sem/ShadowSound.lean`, `Sem/MemShadowSound.lean`,
  `Sem/FinderSoundFnext.lean`, `Sem/FinderSound.lean`, `Sem/FinderSoundSh.lean`, `Sem/Tensor.lean`,
  and `Sem/EvalModel.lean`: vector, aggregate, `mfast`, flat `MemSh`, `loadSh`/`storeSh`/`callWrites`,
  `CollSh`, `partOp`/`partVal` for `ashr`, direct-mode access sets, `flush`/`finalize`/`barrierCheck`,
  `fnext`, `Tensor` parametricity, `runTgStep`/`runTg`, and single-function `Eval` simulation.)*
- **Results of searches no decider checks:** the stage B report of a launch, which the coverage
  block counts, and the evaluator's values the NaN and precision searches report (`Nan/Run.lean`).
  By contrast, `race-relaxed-flag`, `race-texture`, `simdgroup-barrier-divergence`, `hazard-sem`,
  `non-resident`, and `infinite-loop` are all replayed by `airlean-check` (`Check/Replay.lean`).
- **Approximate values:** precise fp32 `exp`, `log`, `sin`, `cos`, `tan`, `tanh` and `pow` (no
  table model fits them), the replay's coarse conversion to half or bfloat, and the replay's
  fast fp32 division without the reciprocal table.
- **Metal 4 tensor operations:** `airlean-check` replays `matmul2d`, `convolution2d`,
  `tensor-op-scope`, and `tensor-op-uniform` via `Sem/Tensor.lean` (still gated behind `--preview`);
  unmodelled tensor intrinsics (slices, element pointers) and value-dependent faults past unmeasured
  cooperative layouts or non-exact type combinations stay "cannot check" ("Textures, tensor
  operations and MPS kernels").
- **Fences and ordered atomics** in the race judge: "cannot check".
- **Stage C:** for `undef-use` claims and unknown values in private memory or vectors the
  decision is on a translated formula (`Tab.query`) whose translation is not proved (`int-overflow`
  claims are handled by `checkAir`).
- **Indirect command buffers and visible functions** where the recording lacks the data: a
  `[[visible]]` function chosen at run time (a select of function pointers), a table the
  recorder could not describe or that changed after the launch was encoded, a table entry not
  set or past the table.
- **Links from the Lean scheduler** to `Atomics.lean` (`GroupSafe` accepts the `AtomicOK` class
  only at bytes a clean run does not touch), `SimdPhases.lean` (the weaker SIMD-phase race
  check) and `Grid.lean` (across threadgroups); see "Threadgroup scheduler".
- **Links from the code to the models.** The measured-footprint bridge of `Grid.lean` and the
  AIR-CFG-to-`Simd.Prog` correspondence are not mechanised. `TaintNI.lean` is not compiled into
  a checker: the Lean monitor on `TaintNIFull.lean`'s model decides instead ("Taint monitor in
  the evaluator"). The executable links are the differential tests each section names and
  `accesscheck` (`tests/leancheck.py`); otherwise the link is by name:
  `tests/test_lean.py::test_python_names_cited_by_the_proofs_exist` fails when a Python
  function, field or path cited by Lean proof comments is gone, and
  `tests/test_lean.py::test_theorems_named_in_docs_are_proved` checks every single-file row of
  the theorem tables above.

## Axioms

To check that the proofs use nothing beyond Lean's kernel and the three standard axioms:

```bash
python3 scripts/lean_forbidden.py lean   # no sorry, admit, native_decide, axiom, ... in any file
cd lean && lake build && lake env lean AxiomAudit.lean
```

`scripts/lean_forbidden.py` scans every Lean file (comments and strings removed) for `sorry`,
`admit`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, an `axiom` declaration,
`bv_decide`, `implemented_by`, `extern`, `unsafe` and `debug` options (`skipKernelTC`);
`tests/test_lean_forbidden.py` runs the same scan in the fast suite.

`lean/AxiomAudit.lean` checks the theorems themselves. It checks that every theorem in its
representative `#audit_axioms` list exists (and `tests/test_lean.py::test_axiom_audit_theorems_and_modules_are_in_docs`
checks that every listed theorem and library module appears in this page), and its second pass
audits **every** constant of the library (all `AIRLean` and `AIRLean.*` modules, over 55,000
constants, including theorems from the tables above that are not individually repeated in
`#audit_axioms`) to ensure none depends on any axiom beyond `propext`, `Classical.choice`, and
`Quot.sound`; on success it prints a line starting with `axiom audit:`. CI runs
`lake env lean AxiomAudit.lean` after the build alongside `leanchecker` and
`scripts/lean_interp_crosscheck.py` (`.github/workflows/lean.yml`), and so does
`tests/test_lean.py::test_axiom_audit`. Add each new headline theorem to the `#audit_axioms` list
at the end of `lean/AxiomAudit.lean`.

## Barrier intervals and collectives (`Epoch.lean`, `EpochSeq.lean`, `Phases.lean`)

`Epoch.lean`: threads are deterministic state machines `step : σ → Act σ α V` (`rd a k`,
`wr a v next`, `halt`) over shared memory `α → V`; `IStep` / `Reach` is the interleaving
semantics. `DRF` asks that no address written by one thread is read or written by another,
measured on each thread's *solo* run from the interval's start memory.

`EpochSeq.lean`: `Seq` is what the interpreter does (threads run one after another to
completion), and `SeqDRF` is its race check on the footprints measured in that run.

`Phases.lean`: `step : σ → PAct` adds `coll t c k` (wait at SIMD-group collective `t`,
contribute `c`, resume with `k r`) and `bar t next` (wait at a threadgroup barrier). `gid` gives
each thread's SIMD group; `comb t contribs lane` computes each lane's result from the
`(lane, contribution)` list of the participating lanes (sum, prefix sum, shuffle, broadcast,
ballot). In `WStep` / `PStep` threads interleave freely; a group's collective fires when every
lane of the group waits at the same collective or has returned (other groups are not
synchronised); a barrier fires when all threads wait at the same barrier; divergence is stuck.
`XStep` is the same semantics recording each thread's history, and `RaceFree` is the race check
on the recorded footprints. `epoch_det`: a recorded execution of one interval that passes
`RaceFree` determines the interval's result; `phased_det` composes the intervals.

## Atomics and benign write/write overlaps (`Atomics.lean`)

### Model

Threads are deterministic state machines as in `Epoch.lean`, with one more step:
`rmw a f k` atomically replaces `m a` by `f (m a)` and continues with `k (old value)`. An RMW is
one indivisible interleaving step. Footprints are taken on each thread's solo run from the
interval's start memory. Every address must fall into one of three classes (`Safe`):

| Class | Condition | Interpreter rule (`tests/sem_ref/machine.py`) |
|---|---|---|
| `Excl` | an address modified (plain write or RMW) by one thread is not read, written or RMW'd by another | the ordinary race check in `Machine.rec` / `Machine._conflict` |
| `AtomicOK` | every access is an RMW (no plain read or write by any thread); all update functions pairwise commute; the continuation ignores the returned value | `Machine.atomic_access` records RMWs with `atomic=True`; `Machine.rec` skips every pair of accesses that are both atomic |
| `LastSame` | only plain writes (no reads, no RMWs), and every writing thread's last value is the same | `Machine._conflict`'s same-value rule (two writes of identical bytes) and `Machine.flush_ww` (deferred write/write conflict, benign when every writer's last value is identical) |

### Theorems

* `atomic_final_unique`: under `Safe`, any two complete interleavings of the interval end in
  the same memory and thread states. The final value of an `AtomicOK` address is the
  composition of all threads' updates applied to the start value, in any order; that of a
  `LastSame` address with at least one writer is the common last value.
* `lastSame_of_same_value`: if nobody reads or RMWs an address and every plain write to it
  stores the same value, the address is `LastSame`.
* `atomicOK_of_op`: RMWs `x ↦ x ⊕ c` for one commutative and associative `⊕`, with unused
  results and no plain access to the address, make it `AtomicOK`. `AOp.comm` and `AOp.assoc`
  prove the side conditions for Metal's 32-bit `atomic_fetch_add`, `_and`, `_or`, `_xor`,
  `_min`, `_max` (unsigned and signed).
* `rmw_old_values_differ`: the values RMWs *return* depend on the schedule (two `fetch_add`s:
  equal final memory, different returned values). This is why `AtomicOK` requires the
  returned value to be unused.

### Limitations

* **Returned values.** When a kernel uses the value an RMW returns (slot allocation, stream
  compaction, "last block done" counters), the theorem does not apply: the output may
  legitimately depend on the schedule. This is not a data race and is not reported as one;
  the returned value is tainted like unknown data (`Machine._schedule_dependent`), so a finding
  that depends on it stays SUSPECT.
* **Accepted by the race check but not covered.** `Machine.rec` skips *every* pair of atomic
  accesses: atomic loads and stores, `exchange`, `compare_exchange`, mixed operations on one
  address (`add` and `max`), floating-point atomic add (not associative). These are not data
  races in the Metal/C++ sense, but their results are not schedule independent. Only RMWs with
  pairwise commuting updates and unused results are covered.
* **Measured vs solo footprints.** For plain accesses `seq_sound` shows that the footprints
  measured in the sequential run suffice; the same bridge for the atomic and write/write
  classes is not mechanised.
* **Granularity.** The interpreter checks 4-byte words with byte masks; the model has abstract
  addresses (one per checked unit).
* **Memory model.** Sequential consistency inside the threadgroup (each access and each RMW is
  one atomic step). Weak-memory behaviour across threadgroups on device memory
  (`Machine.sync_atomic`, `Machine.sync_fence`, `Machine.hb_level`) is out of scope.

## Benign races (`BenignRaces.lean`)

### Model

**Write/write rules.** One 4-byte word in one barrier interval. A trace is the list of plain
writes to it (thread, byte mask, values), latest first; `mem` is the word after it. A record is
what `Machine.rec` keeps per thread: the union of the thread's masks and a snapshot. `recOld`
takes the word after the thread's latest write; `recNew` keeps the thread's own earlier value
for bytes the latest write did not cover (the interpreter keeps `recNew`). `FlushOK` is
`flush_ww`'s test (two writers' snapshots agree on every byte both wrote); `PairOK` is
`_same_value`'s test made at every write against every other thread's record so far.
`Interleaving tr tr'`: the same per-thread write sequences, in another order.

**Test-and-set.** An instance of `if (p(flag)) flag = K;` is `start`, `chk b` after the load
(`b = p(value)`) or `done`; `TStep` interleaves loads, stores of `K` after a true test, and
skips. `done` carries nothing about the loaded value: that is what `compile._flag_reads`
checks statically.

### Theorems

* `recNew_last`: a `recNew` snapshot holds, on its mask, the thread's last value per byte.
* `final_unique_of_agree`: if the writers' last values of each byte agree, every interleaving
  of the same per-thread writes ends with the same word.
* `flush_sound`, `pairwise_sound`: `FlushOK` and `PairOK` on `recNew` records imply that
  agreement, so both rules are sound under condition 5 of "Conditions the stage B run must
  meet".
* `word_snap_unsound`, `word_snap_fixed`: with whole-word snapshots (`recOld`), `FlushOK`
  accepts a two-thread byte race whose interleavings end differently; `recNew` rejects it.
  `tests/test_regression_fp.py::test_last_value_of_bytes_another_thread_overwrote_is_a_race`
  is this trace as a kernel.
* `tas_final`: every complete interleaving of the test-and-set instances ends with the flag `K`
  if `p` held on the start value, else the start value, whatever the schedule. Other reads of
  the flag (other lines) stay ordinary races. `tas_old_value_differs`: an instance that keeps
  the loaded value sees `true` in one schedule and `false` in another, so a test-and-set whose
  loaded value feeds anything else is a real race
  (`tests/test_regression_fp.py::test_test_and_set_with_other_effects_stays_a_race`).

### Limitations

* Sequential consistency, as in `Atomics.lean`. For test-and-set on the GPU the final flag is
  the coherence-last store, and every store writes `K`; a store needs a load that saw the test
  hold, so some load reads the start value (no out-of-thin-air values).
* Values are fixed per thread (the traces are the same writes in another order). Atomics'
  returned values are the only schedule-dependent values not reported as races themselves.
* A merged read record names only its latest line, so `_flag_set` sees the test-and-set load
  even if the thread also read the flag at another line in the interval. Hiding that read's
  race needs a write of the test value between two loads, which is a non-exempt write against
  the same record and is reported. An argument, not mechanised.
* The duplicate-index label (`documented behaviour:` on PyTorch `index_put_`, `scatter_set_*`,
  `index_copy_*` races, docs/findings.md) keeps the finding and its tier, so it hides nothing.
  Its claim that duplicate indices cause the race is not modelled.

## Barrier progress and barrier divergence (`Barriers.lean`)

### Model

All of the finite type `ι` is the threadgroup. Thread `i` executes the instruction list
`prog i`; `op` is any non-blocking step, `bar t` a `threadgroup_barrier` at call site `t`. The
state is every thread's program counter; a thread past the end of its list has returned.
* `SStep` (Metal specification): a thread at `op` steps at any time; the barrier fires only
  when every thread waits at a barrier. A returned thread never arrives.
* `AStep` (Apple GPUs and the interpreter's `Machine.run_tg`): returned threads do not block;
  the barrier fires when every thread that has not returned waits at a barrier.

Neither scheduler compares call sites when it fires. `Machine.run_tg` also fires, and reports
`barrier-divergence` when the waiting threads are at different call sites.

### Theorems

* `barrier_progress` (equal barrier counts): no infinite execution exists, every execution
  that cannot be extended has all threads returned, and from every reachable state all threads
  can return. No fairness is needed.
* `barrier_deadlock` (two threads with different barrier counts): no reachable state has all
  threads returned; every stuck state has a thread waiting at a barrier forever and a returned
  thread; every execution reaches such a state after finitely many steps.
* `same_sites_no_report`: if all threads execute the same sequence of barrier call sites, two
  threads waiting at barriers wait at the same site, so `barrier-divergence` cannot fire.
* `apple_no_deadlock`, `apple_terminates`: under `AStep` every stuck state has all threads
  returned and every execution is finite.
* `astep_of_sstep`, `sstep_of_astep_uniform`, `reach_apple_iff`: with equal barrier counts the
  two schedulers reach the same states, so the interpreter's schedule is one of the
  specification's.

### Limitations

* Each thread's instruction trace is fixed. This is justified when the program is race free
  (its execution is schedule independent, `phased_det`); data-dependent traces in racy
  programs are not modelled.
* Threads that return before a barrier the others still execute deadlock under the
  specification (`barrier_deadlock`) but run to completion on Apple GPUs
  (`apple_no_deadlock`). This is reported as a SUSPECT `barrier-divergence`
  (`exit_before_barrier`, on by default). Threads waiting at different call sites at the same
  time are reported DEFINITE.
* Waiting at different call sites with equal counts is not a deadlock in either model;
  `same_sites_no_report` only shows that the report is silent when the site sequences agree.
* SIMD-group barriers and collectives (`Phases.lean`) and spin-waits on memory (reported by
  `Machine._finish_stuck` as `nonterminating`) are not part of this model.

## Grid level (`Grid.lean`)

Threadgroups of one dispatch share device memory and are scheduled arbitrarily. `Grid` is a
set of threadgroups, each a deterministic solo system (`Det`); `Indep` says their device
footprints, taken over every solo execution, do not conflict. `grid_final_unique`: every
interleaving of all threads of all threadgroups ends in one state; `grid_seq_det`: it is the
state of the threadgroup-by-threadgroup run. `tg_det` / `grid_phased_det` take `Phases.lean`'s
threadgroup model (threadgroup memory private, device memory shared) and show that a
threadgroup whose run passes the per-interval race check is `Det`.

**Gap:** `Indep` is on footprints over all executions from the dispatch's start memory; a run
measures each threadgroup once, from the memory the earlier threadgroups left. That the
measured sets cover these footprints (the `seq_sound` argument one level up) is not mechanised.

## SIMD-group lock-step (`Simd.lean`, `SimdOrder.lean`, `SimdPhases.lean`)

`ASimd` states assumption A-SIMD on structured programs (`ins`, `seq`, `ite`, `loop`) executed
with an active-lane mask. `lockstep_order`: in every execution, every instruction before a
reconvergence point is issued before every instruction after it. `divergent_unordered` /
`divergent_both_orders`: the two arms of a branch can be issued in either order.

`SimdOrder.lean` nests both. `Before P i j` (`i` in the first part of a sequence whose second
part holds `j`, inside sequences and branch arms) gives `before_ordered`; `Arms P i j` (the two
arms of one branch) gives `arms_both_orders`, for any two active lanes. In the control-flow
graph, `Before` is "reachable without a back edge" and `Arms` "neither reaches the other";
`Machine.divergent_lines` uses the latter (`CFunc.reach`). The CFG-to-`Prog` correspondence is
not mechanised, and the AIR is not what the GPU runs: in `if (l == 0) buf[0] = 5; out[l] =
buf[0];` LLVM moves the load into the other arm, so the GPU reads the old value in lanes 1..31
(`ls_merge`).

`SimdPhases.lean` refines `Phases.lean`'s race check instead of its
semantics. In the `Phases.lean` model a running lane has taken part in every collective of its
group so far (`GInv`), so an access at phase `n` of one lane happens before an access at phase
`n' > n` of another. `MemInvP` (memory holds the view of the writer with the highest phase)
and `value_at_read` (a read's value is fixed by the reader's position) replace `MemInv` and the
private-view argument of `Phases.track`. Not covered: accesses inside loops (each iteration's
pair is ordered, but in alternating directions), unstructured control flow, collectives that
only some lanes execute (A-SIMD only, condition 3), and lock-step values: the interpreter runs
the lanes one after another, so a conflict across a reconvergence point stays SUSPECT.

## Occupancy-bound execution (`Progress.lean`)

`Machine._resume_parked` parks a threadgroup whose threads all spin on memory only another
threadgroup can change, and runs the next ones. No report when an earlier threadgroup released
it; SUSPECT `occupancy-hang` when a later one did.

**Model.** Threadgroups `0 .. n-1` of `m` threads; each thread executes a fixed list of
`sig f` (set flag `f`, never reset) and `wait f` (spin until `f` is set). `Step C` launches
threadgroups in index order while fewer than `C` launched ones are unfinished; a resident thread
whose next action is enabled takes it. Spinning is not a step, so every execution is finite
(`no_infinite_exec`); an execution that cannot be extended is where a fair hardware execution
spins forever (an enabled step stays enabled, so weak fairness suffices).

**Theorems.**
* `obe_terminates`: under `Released` (every `wait` has a releasing `sig` in an earlier
  threadgroup, or in its own threadgroup earlier in a time order that extends program order),
  for every `C ≥ 1` every execution ends with every threadgroup finished. This is the
  no-report rule.
* `obe_hang`: if threadgroups `i .. i+C-1` each have a thread waiting for a flag that only
  threadgroups `≥ i + C` set, no execution finishes.
* `obe_hang_needs_all`: one threadgroup waiting for a later one is not enough: with `C = 2`,
  threadgroup 0 waiting for threadgroup 2 always finishes, because threadgroup 1 frees its
  slot. A release by a later threadgroup is a hang only for some capacities and some
  neighbours, hence SUSPECT; a DEFINITE `occupancy-hang` would need `obe_hang`'s hypothesis and
  a measured `C`.

`tests/test_sem_sync.py` checks the interpreter on both sides (`spin_on_earlier`, `spin_chain`
with a release inside the threadgroup: no finding; `spin_on_later`: SUSPECT only).

**Limitations.** Each thread's list of waits is fixed: a wait whose flag depends on what the
thread observed (a decoupled look-back reading "aggregate" and moving to the previous tile) is
covered only when every list it can produce satisfies `Released`. Flags are monotone; a
location that is reset and reused is outside the model. The rule is checked on the sampled
threadgroups only. Waits inside one SIMD group (`fp_lane`) are not modelled. A-OBE is measured,
not documented: Apple documents compute forward-progress guarantees only from Apple11
(`docs/apple-gpu.md`).

## Single-thread evaluator (`Sem/Eval.lean`, `Sem/Ops.lean`, `Sem/Events.lean`)

`Sem/Eval.lean` runs one thread over the AIR syntax of `IR/Syntax.lean`. It is generic over
the primitive operations: `Ops σ` (`Sem/Ops.lean`) is a record of functions for integer and
float arithmetic, comparisons and casts (one scalar lane each), GEP, pointer comparison and
casts, `bitcast`, memory (`alloca`, `free`, `load`, `store` over a memory state `σ`) and calls
of declared functions; `ThreadCtx.builtin` gives the values of the AIR builtin parameters as
`Machine.builtin_value` does. The evaluator splits vectors into lanes, propagates poison,
replaces undef by zero (and notes that it did), and faults with `Fault.poisonUse` on poison or
undef in a branch or switch condition, an address, a divisor or an alloca count.

`prepare` compiles a module once: locals become indices into a register array, constants are
computed once, blocks are laid out in one instruction array per function, and each phi node
becomes a move on the edges into its block. A barrier, SIMD-group collective, atomic or fence
stops the thread with a `ThreadEvent` (`Sem/Events.lean`); the threadgroup scheduler answers it
with `resume`. With `Prog.yieldShared` (set by the scheduler) loads, stores and calls on shared
memory are events too, so the memory state is thread-private. Barrier and collective events
carry the site's priority (`prioOf`: reverse post-order index of the block, then the line). A
step budget, a call depth limit and an optional trace hook (line, value, notes per produced
value) complete the interface.

`lake exe evaltest` (test-only, `lean/EvalTest.lean`, run by `tests/test_lean_eval.py`) runs
loops, phi swaps, calls, recursion, allocas, poison and undef cases and scheduler events with
stub primitives; `evaltest bench N` prints the step rate (the test only catches a gross
regression). With the real primitives the evaluator is compared with the interpreter by
leandiff ("Differential tests of the Lean evaluator").

## Integers (`Sem/IntSpec.lean`, `Sem/Int.lean`, `IntCheck.lean`)

`Sem/IntSpec.lean` is the specification: LLVM 14 LangRef integer semantics on `BitVec w` with
poison, built on `PoisonOr` vendored from lean-mlir (Apache-2.0, notice in the file). Division
by zero and `INT_MIN / -1` are immediate UB (`Fault.divByZero`, `Fault.divOverflow`), also for
`i1`. `Sem/Int.lean` is the executable: the same operations on a `UInt64` holding the low `w`
bits, proved equal to the specification for every `w ≤ 64` by general lemmas on `toNat` (no
`bv_decide`, no `native_decide`), and lifted to `Val` lane by lane (`Int.V`).

- **Model choices** (Lean answers `unsupported`, never a value): widths above 64, `undef`
  operands, `air.clz`/`air.ctz` of 0 with the zero-is-undefined flag,
  `air.extract_bits`/`air.insert_bits` with `offset + bits > width`, `llvm.bswap` of a width not
  a multiple of 16, `*.with.overflow` on vectors. A poison divisor is `Fault.poisonUse`; a
  poison dividend gives poison. `freeze` of poison takes a value the caller chooses.
- **The `Val` layer** (`Sem/IntVProof.lean`): operand decoding (`ints_enc`), every integer
  `BinOp` and flag on value-or-poison operands (`binop_eq`), `icmp`, `select`, casts, `freeze`,
  lanes (`lift_vec`: a vector instruction is the scalar one lane by lane, scalars replicated)
  and intrinsic dispatch, with one corollary per modelled intrinsic. `sdiv`/`srem` of a poison
  dividend by -1 gives poison although the dividend could be the minimum value (a missed
  fault, never a false one). Tested only: `splitOn` on concrete names, the `unsupported`
  answers listed in the file, and calls with too few operands (well-formed IR has none).
- **Link to the Python:** `tests/test_lean_int.py` runs `lake exe intcheck` (test-only) and
  compares it with the interpreter's own closures (`compile.make_int_binop_closure`, the
  `icmp`, cast, `select`, `freeze` and vector compilers, `intrinsics._make`) and with the
  Python symbolic engine's concrete rules (`tests/symb_ref/ops.py`): exhaustive for widths 1 to
  8 (1 to 4 for three-operand intrinsics), edge and random values for 16, 32 and 64, every
  flag, poison operands.

## Floats (`Sem/FloatSpec.lean`, `Sem/Float.lean`, `Sem/FloatProof*.lean`, `FloatCheck.lean`)

`Sem/FloatSpec.lean` is the specification: round-to-nearest-even of the exact real result, on
Lean core's logical float model (`Init/Data/Float/Model`, part of the toolchain), instantiated
at binary16, bfloat16, binary32 and binary64, with `fma`, `fmod` and truncation added in the
same style. `Sem/Float.lean` is the executable, on bit patterns in a `UInt64`: an IEEE core
(integer softfloat with one rounding function; binary64 arithmetic calls the specification)
and on top the Apple layer the interpreter models (`tests/sem_ref/fp.py`): with the module's
`ftz` flag fp32 inputs and outputs are flushed (`fp.ftz32`); a product, quotient or fma is
flushed on its exact value (`tinyFix`, `fp.rz32`: a result of `±2^-126` whose exact value is
below it becomes a zero of its sign; docs/apple-gpu.md 4.3); bfloat is computed in fp32 and
rounded through it (`fp.rbf16`); half is never flushed; arithmetic NaNs are canonical
(`fp.canon`); `fmin`/`fmax` follow `intrinsics._hw_minmax`; `air.convert` to integers
saturates and `fptosi` out of range is poison.

- **Exact or approximate:** `exactAir`, `exactLlvm` and `rcpDivision` mirror
  `intrinsics.exact_air_float`, `intrinsics.exact_llvm_float` and `compile.rcp_division`. An
  approximate operation (transcendentals, fast-math division and square root, ...) returns its
  value with `approx := true`, computed through Lean's native `Float` (the host libm); no exact
  result uses native floats. A binary64 NaN result is also marked approximate, since the host
  keeps payloads the specification canonicalises. `erf` has no Lean model and answers
  `unsupported`. Context-dependent cases (fast-math contraction, folded constants, which
  `fmin` operand is a constant) are left to the evaluator.
- **Proved, the IEEE core** (theorem table): on every input bit pattern of binary16, bfloat16
  and binary32, every operation of the core returns the specification's bits: rounding, field
  extraction, conversions between all four formats, integer to float, `fadd`, `fsub`, `fmul`,
  `fdiv`, `frem`, `fma`, square root, and truncation to an integer (also binary64). Division,
  square root and sums of far-apart operands keep at least 30 bits and a sticky bit; the
  specification computes a shorter quotient or root with an `Accuracy`. `Sem/FloatProof2.lean`
  shows both round the same real number: rounding only sees in which interval between halfway
  points the value lies (`rneN_sticky`, `rneN_class`).
- **Proved, the Apple layer:** each function equals a specification written with the IEEE
  operations and `flush` (a subnormal becomes a zero of its sign, `unpack_flush`): `binop`,
  `wrapBin`, `sqrt`, `fma` (`FloatProofLayer`), min/max/median/clamp/saturate and `fcmp` (the
  integer `key` orders values as IEEE comparison does, `-0 = +0`), conversions, integer to
  float over every 64-bit magnitude, floor/ceil/trunc/rint/round, `fptosi`/`fptoui` poison and
  the saturating `air.convert` (`FloatProofApple`, `FloatProofRem`). bfloat16 arithmetic
  through binary32 is `bfOf r32 rbf`: a zero of the binary32 result's sign when the binary32
  result `r32` is a denormal or zero, else the bfloat16 IEEE result `rbf` (one rounding of the
  exact value); the bfloat16 fma is the binary32 fma converted to bfloat16 (two roundings, as
  measured). The flush on the exact value (`tinyFix` with `tinyBin`, `tinyFma`) is part of the
  specification on both sides of `binop_eq` and `fma_eq`; it is linked to the GPU by
  measurement and to the interpreter by
  `tests/test_lean_float.py::test_tiny_results_flush_on_the_exact_value`.
- **Not proved (tested only):** the approximate functions (host libm values), `rsqrt`, `fdim`,
  `fmod`'s Apple special cases, `ldexp`, `nextafter`, `sign`, `step`, `copysign` and the
  intrinsic dispatch (`airFloat`, `llvmFloat`). `isqrt` checks its Newton result and falls
  back to `Nat.sqrt`, so `isqrt_eq` is immediate.
- **Tested:** `lake exe floatcheck --self` (test-only) compares the core with the
  specification: exhaustive over 16-bit inputs for unary operations and conversions, random and
  edge operands for the binary ones and for binary32.
- **Link to the Python:** `tests/test_lean_float.py` compares `floatcheck` bit for bit with the
  interpreter's own closures (`compile.make_float_binop_closure`, the cast methods,
  `intrinsics._air_float`, `intrinsics._llvm`, `intrinsics._convert`) on random and edge
  operands for every format, with and without FTZ, and exhaustively over 16-bit inputs for
  conversions and exact unary intrinsics (marker `slow`).

## Layout and memory (`Sem/Layout.lean`, `Sem/Mem.lean`, `MemCheck.lean`)

Type layout under the module's datalayout, GEP offsets, and byte-addressed memory per
allocation (device buffers, constant data, threadgroup memory, `alloca`s, globals) with typed
loads and stores. The rules are those of `tests/sem_ref/layout.py` and `Machine.gep_terms`,
listed in the module comments.

- **Memory.** An allocation has an id (from 256 on, as `state.RAW_UIDS`; 0 is null), an
  address space, its bytes, one state byte per data byte (uninitialised, initialised, `undef`,
  `poison`) and a liveness flag. Faults are raised on access only: `nullDeref`, `dead`, `oob`
  with the allocation, offset, size of the access and of the allocation. A GEP never faults: a
  pointer outside its allocation faults when it is used (the monitor marks an `inbounds` GEP
  that left its allocation as a `gep-oob` value). Reading uninitialised bytes returns them
  with a flag; a scalar with a `poison` (`undef`) byte loads as `poison` (`undef`).
- **Pointers in memory** are the interpreter's addresses (`Alloc.base`: `id · 2^40 + 2^39 +
  off`; the plain number for id 0), so pointer bytes are the same in both. A pointer whose
  offset leaves its 2^40-byte window cannot be stored (`unsupported`).
- **Model choices** (Lean answers "cannot check", never a value): integers wider than 64 bits
  in memory, `<N x i1>` loads and stores, access through a raw GPU address or an unknown
  allocation id. Padding bytes of a stored aggregate become `undef`. Alignment is not modelled.
  Views of one `MTLBuffer` are handled above this layer (the replay's `aliasMem`, the finder's
  `Cfg.view`).
- **Link to the Python:** `tests/test_lean_mem.py` runs `lake exe memcheck` (test-only) on
  every type and constant GEP of the regression fixtures' AIR and of `tests/kernels/`, and on
  seeded random types under three datalayouts; sizes, alignments, field offsets, strides, GEP
  offsets, encoded bytes and decoded values must be equal.

## AIR parser (`IR/Lex.lean`, `IR/Parse.lean`, `IR/Dump.lean`, `IR/Print.lean`)

`AIRLean.IR.Parse.parseModule` reads AIR text (LLVM 14, typed pointers) into the AST of
`IR/Syntax.lean`. It follows the Python reference parser `tests/air_ref/parse.py` decision for
decision: the same tokens (`Lex.tokenize` follows `_TOKEN_RE`), one logical line at a time, the
same kernel metadata reading (`_kernel_arg`, `_kernel_info`, `_fill_module_md`, static
initialisers). Float literals become exact bit patterns: decimal rounded to nearest even as
Python's `float()` (exact integer arithmetic, `Lex.decimalToDouble`), `0x` binary64, `0xH` half,
`0xR` bfloat, and an error when the value is not exact in a narrower type. Anything else is an
error with its line. Where `parse.py` accepts a malformed construct (a negative alignment,
index or kernel argument position) the Lean parser fails closed. Not kept: `tail`, call-site
return and argument attributes, the alignment of atomics, `!air.version` and
`!air.language_version`; an atomic `syncscope` is an error. `!dbg` attachments stay raw text.

An indirect call `call T %f(args)` is a call of the reserved callee `airlean.indirect_call`
(`indirectCallee`) with `%f` as first argument: no evaluator models it, so a run that reaches it
stops ("cannot check"), and the module's other kernels stay checkable. A call through a
recorded visible function table never reaches the evaluators as one: `IR/Devirt.lean`
(verdictcheck `devirtualize`, before `metal-link`) makes it a `switch` over the recorded
entries with one direct call each, the default calling `airlean.function_table_entry_not_set`,
which no module defines (the run stops there). `monitorcheck` binds a kernel argument marked
`air.arg_unused` (a table made direct) to zero.

**Who parses.** No production path parses AIR in Python; the Python parser is only the test
reference `tests/air_ref/` (`tests/test_imports.py` keeps it out of `airlean/`). Every Lean
executable that takes a program parses the `.ll` itself: `airlean-check`, `leaneval`,
`monitorcheck`, `hazardcheck`, `coveragecheck`, `symbcheck --air`, `proveCheck`, `verdictcheck`
(the lints and AIR facts) and `overflowcheck`. Python sends the `.ll` path. A module the Lean
parser rejects is "cannot check" (an `error` answer), not a crash.

Stage B takes its program from the launch directory: launch.json names the `.ll` file (`air`,
an absolute path) and the kernel, and `leaneval`, `monitorcheck` and `hazardcheck`
(`air_file` requests, `HazardAirFile.lean`) parse what the kernel uses with
`Kernel.parseKernel` (`IR/Kernel.lean`): the kernel, its static initialisers and the functions
they reach, found from the define lines of one lazy pass over the file, with the module's
types, globals and metadata. A kernel it cannot parse is not analysed (`parse error at line N:
...`); a construct the parser rejects in a function the kernel does not reach does not stop
it. The finder's answer carries what Python needs of the kernel (`setup.air`: the function
names, the texture arguments, the opcode, flags and callee of each finding's line), and
`Kernel.ptrtointConst` answers whether a constant `ptrtoint` occurs. `leaneval` keeps an LRU
cache of up to 256 parses (by path, size, modification time and kernel); `overflowcheck` parses
the whole file and keeps its last parse. `parseKernel_roots` and `parseKernel_closed` state what
the evaluation needs of the result: every function the kernel can reach that the file defines is
there with its body.

**Tests** (nothing about the parser is proved; the links to the Python are differential
tests):
- `lake exe airparse` (test-only) reads `.ll` paths on stdin and prints each module's canonical
  text (`IR/Dump.lean`), the same text `tests/air_dump.py` writes for `parse_module`'s result;
  `tests/test_lean_parse.py` requires equal text or a rejection by both, on a module with every
  construct, malformed modules, the compiled `tests/kernels/*.metal`, the regression fixtures,
  and the cached AIR when present (a sample; all of it with `slow`). `airparse --roundtrip`
  prints a module back to `.ll` (`IR/Print.lean`) and parses it again: the same module up to
  line numbers. `airparse --json` checks the Lean parse against the module `IR/FromJson.lean`
  reads from Python's JSON (`tests/air_ref/tojson.py`), field for field.
- `tests/test_lean_kernel.py` compares `airparse --kernel` with the whole-file parse of the
  text trimmed to the kernel (`tests/trim_ref.py`): the same module up to metadata lines,
  attribute groups and declarations nothing names, and the same `ptrtointConst`, on
  hand-written modules, the regression fixtures, `tests/kernels/*.metal` and a sample of the
  cached AIR.

### What Python reads of a kernel (`Verdict/AirInfo.lean`) and devirtualisation (`IR/Devirt.lean`)

verdictcheck answers, from `Kernel.parseKernel` of the `.ll` file (kept per path, size,
modification time and question):
- `kernels`: the `!air.kernel` names (for `python -m airlean.overflow` on a file);
- `kernel`: the argument list with name, type name, address space, location index, access,
  `unused` and the float/int class of a buffer's element type; the function constants and
  externally initialised globals the kernel reaches; the one float type of its device stores
  (used by `airlean kernel`'s buffer slots, the NaN search's binding kinds, overflowcheck's
  function-constant list, stage D's argument names, `airlean/tools/upstream.py`);
- `guard_site`: the load or store of a finding's line, its `getelementptr` index and buffer
  argument and the phis naming its block (`patch.py`'s guard).

A kernel Lean cannot parse is `{parsed: false, reason}`, and the caller does not analyse it
(`airlean/airinfo.py` asks). `tests/test_air_info.py` compares the answers with what the Python
reference parse gave (`tests/fixtures/lean_answers/air_info.json`) on the regression fixtures, the compiled
`tests/kernels/*.metal` and a sample of the cached AIR.

`IR/Devirt.lean` follows the Python reference `tests/tables_ref.py` line for line: the same
site recognition (the `get_function_pointer_visible_function_table` call, the casts and loads
of the slot, the one indirect call through it), block split, phi relabelling, `air.arg_unused`
marking and declarations, on the same text, so AIR line numbers and findings do not change. A
call it cannot make direct (an escaping slot, a malformed table, two types for one callee) is
`Unsupported` with the reason, and the launch is not analysed. `devirt_check` is the check
after `metal-link` that every called function has the declared type. `cases_iff`: the switch
has a case for exactly the set entries. `tests/test_devirt.py` compares Lean and the reference
on random kernels and tables (sites, casts, phis, metadata, malformed tables) and on compiled
kernels with visible function tables; the one difference allowed is the label of a block whose
name holds a regular-expression character, which the reference's pattern does not escape.

## Threadgroup scheduler (`Sem/Group.lean`, `Sem/Combine.lean`, `Sem/GroupSpec.lean`, `Sem/GroupEval.lean`)

`Group.loop` runs one threadgroup as `Machine.run_tg` does, one move at a time; `runGrid` runs
threadgroups one after another as `Machine._run` (device memory carries over, threadgroup
memory is fresh) and folds each threadgroup's final thread states into its result with the
caller's `keep` (for evaluator threads: the collective results read from inactive lanes or not
computed, the evaluator's notes). A thread is `next : σ → Yield σ M`: a shared-memory load or
store, an atomic, a fence, a SIMD-group collective, a barrier, `done` or a fault. The schedule
is a list of choices (`run t`, `fire g`) a certificate can name; when it runs out, the default
order is the interpreter's (lowest runnable thread first; then every SIMD group fires the
waiting collective of lowest priority; then the barrier).

**Collectives** are computed from every participating lane at once (`collAll` in
`Sem/Combine.lean`, as `intrinsics._collective_impl`; reads of inactive lanes marked). Integer
collectives are exact. Float reductions and scans (binary16, bfloat16, binary32) are bit-exact
in the measured orders: `sum`/`product` a butterfly over the full width with inactive lanes as
the identity, `min`/`max` a linear pass in lane order (NaN loses, lowest lane wins ties),
prefix scans a Sklansky scan shifted by one lane; each step is `Float.binop`. A poison operand
makes the results that depend on it poison; an undef one is zero and marks them approximate.
`simdgroup_matrix_8x8_multiply_accumulate` is a collective too (`mmaAll`, `tensorops.mma8`: an
fma chain over `k` ascending, fp32 accumulation, half rounding every step). Barrier divergence,
an exit before a barrier and a collective with inactive lanes are `Note`s, and the run goes on,
as in the interpreter. Every access is a row of the table `accesscheck` reads (`tg epoch space
alloc offset size kind value thread`), so `safeB`/`crossB` decide races on tables Lean produced.

**Evaluator threads** (`Sem/GroupEval.lean`). A thread is the evaluator's thread and its
thread-private memory (allocas, the evaluator's memory state); the evaluator runs with
`Prog.yieldShared`, so it stops at every load, store and call touching shared memory (address
spaces 1, 2, 3), and the adapter turns each event into one request: loads and stores through a
`Codec` (bytes of a value: `size`, `enc`, `dec`), `llvm.memcpy`/`memmove` as a load then a
store (one side may be private), `llvm.memset` as a store, any other call with a shared pointer
`Fault.unsupported`. Barriers and collectives carry the site's priority (the block's reverse
post-order index, then the line: `Eval.prioOf`, `Eval.rpoOf`, the order of `compile.py`'s
`compute_ipdom` search), so collective sites fire in `Machine.run_tg`'s order; collectives say
which arguments are constants (`shuffle_and_fill_*` with a constant fill operand give it to
lanes whose source is inactive, as `const_fill`). Every request holds the thread's state, and a
`done` or `fault` request gives the final state; a fault carries its line, so `leaneval` and the
witness replay need no second run of the thread (an atomic's request says whether it may write:
its access fault is then a write fault, `GroupEval.faultAt`, as `Machine.atomic_access` checks
it). The threadgroup state is updated in place.

**Spin-waits** follow `Machine.run_tg` and `Machine._run`. A thread counts its polls (an atomic
other than a plain store that left the bytes as they were; `note_poll`); after 64 identical
polls (same line, location and bytes) its request is `Yield.spin`, which does not run. When no
thread can run, spinners whose bytes changed continue first (`wake`), then collectives fire; if
spinners remain, the run stops unfinished (`loop` returns `false`: the threadgroup is parked),
else the barrier fires. `leaneval` keeps parked threadgroups with their threadgroup memory and
resumes them as `_resume_parked` does: after each threadgroup, every parked one whose polled
bytes changed, until none does; at the end the spinners of a threadgroup still parked run
20,000 more steps without counting polls (`_finish_stuck`), and one still spinning then is the
`nonterminating` fault at its spin line. For `runGrid` a parked threadgroup is "cannot check".
The witness replay runs a parked threadgroup again after the threadgroups launched before it
("Witness replay").

**Trace.** `St.traceCap` above 0 turns on the event trace (`St.trace`, `Event`): every load,
store and atomic with its thread, location, bytes read and written and line, and every barrier
firing; `leaneval --trace` prints it (docs/leandiff.md). It changes nothing else of the run.

**Proofs.** `GroupSpec.lean` maps a threadgroup to a `Phases.Kernel` (one address per byte; a
load of `n` bytes is `n` reads) and proves that every move is a run of model steps (`act_sim`,
`fireSg_sim`, `fireBarrier_sim`), hence `loop_star`, `loop_run`, `run_unique` and
`sched_indep`, for any thread type, so for evaluator threads too (`eval_loop_run`,
`eval_sched_indep`: the model's thread step is the evaluator's run to its next shared access or
synchronisation). Memory is any `Mem` with a byte view it is `Lawful` for (`byteMem` is one).

Under `safeB` (`PhasesLast.lean`, `Sem/GroupSafe.lean`): `RaceFreeL` allows, besides exclusive
addresses, addresses no thread reads whose writers' private views agree at the end (`SameAt`);
`epoch_detL` and `phased_detL` are `epoch_det` and `phased_det` under it (the final value of
such an address is its last writer's view, `last_writer`). `loop_runL`, `run_uniqueL` and
`sched_indepL` take `TableSafe` (`safeB` at every byte of every interval) in place of
`TableExcl`. `AtomicOK` needs no argument: a byte a clean run touches has an `r` or `w` row, so
only untouched bytes are all-atomic. `LastSame` rests on the value invariant `VInv` (a thread's
last `w` row on a byte holds its private view there), carried through copies of `GroupSpec`'s
simulation lemmas (`act_simV`, `fireSg_simV`, `loop_specV`).

**Tests.** `lake exe grouptest` (test-only, `tests/test_lean_group.py`): stub-thread
scenarios, evaluator threads on hand-built IR (barrier exchange under two schedules,
collectives, atomics, compare-exchange with a private expected value, `memcpy`/`memset`,
collective priority, constant fill, float atomics), their tables through `accesscheck`, random
integer collectives against `intrinsics._collective_impl`, and random float reductions and
scans (edge operands, inactive lanes, poison, flushing on and off) plus `simdgroup_matrix`
multiply-accumulates against `_collective_impl` and `tensorops.mma8`, bit for bit.

**Limitations.**
- Atomics, fences and `exec` moves are outside the model: runs containing them are not covered
  (the evaluator's threads use `exec` until they yield their shared loads and stores).
  `AtomicOK` is covered only at bytes a clean run does not touch: schedule independence of
  atomics needs commuting updates whose returned values are unused (`Atomics.AtomicOK`;
  `Atomics.rmw_old_values_differ`), which a table cannot show. `TableExcl` and `TableSafe` are
  both stronger than the SIMD-phase check of `SimdPhases` (the table has no phase column).
- Shared memory keeps `Sem/Mem.lean`'s byte states as extra bytes: a load's answer is the data
  bytes, followed by their states when one is not initialised, and a value with poison bytes
  is stored with a second store of its states to address space `space + 4`
  (`GroupEval.stateLoc`; such rows are in the table). Poison stored to threadgroup memory is
  kept (to device memory it is `Fault.poisonUse`, as the interpreter reports it); undef bytes
  are stored as initialised zeros; a load that reads an uninitialised byte is recorded per
  thread (`Th.uninit`). `Concrete.bytes` is `Lawful` only while every byte is initialised, so
  the `GroupSpec` theorems do not cover runs that read uninitialised or poison bytes. A
  zero-length `memcpy`/`memset` and `llvm.lifetime.*` on shared memory do nothing.
- Atomics on private memory, LLVM float `cmpxchg`, and `atomicrmw fmax`/`fmin` are
  `Fault.unsupported`; float `atomicrmw xchg fadd fsub`, AIR float atomics (including AIR float
  compare-exchange), and `coherent(device)`/`coherent(system)` loads and stores are computed
  (`GroupEval.rmwF`).
- The cross-threadgroup step (`Grid.lean`) and occupancy (`Progress.lean`) are linked by name
  only; spin-waits are scheduled as the interpreter does (above), outside the model.
  Orderings, scopes and fence flags travel with the requests; the replay's relaxed-atomics
  model reads them (`GroupEval.ordOf`, "Relaxed atomics").
- Polls are atomics only: a volatile load that polls (`machine.note_poll` counts those too) is
  not seen as one, so such a spin runs into the step budget ("cannot check").

## Executable access-set check (`AccessSets.lean`, `AccessCheck.lean`)

`AccessSets.lean` defines Boolean checks on an *access table* (every recorded access to one
address in recording order) and proves them equal to the definitions: `safeB` (per address and
barrier interval: exclusive access, atomics only, or equal last written values; `safeB_iff`),
`indepB` (`Grid.Indep`: no conflict across threadgroups; `indepB_iff`) and `crossB` (`Indep` or
atomics only, what the interpreter accepts across threadgroups; `crossB_iff`). An atomic that
did not write (a load, a failed compare-exchange) is kind `l`: a read for `Excl`, as `rd` in
`Atomics.lean`, and atomic for `AtomicOK`, which then goes beyond `Atomics.AtomicOK` (no reads)
as the interpreter does. Cross-threadgroup atomics are outside `Grid.lean`.

`lake build accesscheck` (test-only) compiles `AccessCheck.lean`. It reads the table line by
line (`tg epoch space store offset size kind value thread`) and prints the bytes that are not
`Safe` (`u tg epoch store byte`) and the device bytes that are not `CrossOK` (`d store byte`).
The grouping is proved (`AccessGroup.lean`, `Sem/GroupTable.lean`): `accesscheck` adds each
line's bytes to hash maps keyed by interval byte `(tg, epoch, space, store, byte)` and by
device byte (`addAll`), and prints the keys whose list fails `safeB` or `crossB` (`bad`);
`mem_badU`/`mem_badD`: a key is printed exactly when the table's accesses to it, in table order
(`accsOf`, `devOf`), fail `Safe`/`CrossOK`. `badU_nil_iff`: on the scheduler's table
(`Row.toLine`), no `u` line is `TableSafe`, the hypothesis of `sched_indepL` ("Threadgroup
scheduler"). Not proved: splitting the text and decoding the hex value.

`tests/leancheck.py` (test-only) checks the interpreter's race search against `accesscheck`;
the race verdicts themselves are the witness replay's ("Witness replay"). For one interpreter
run it logs the accesses `Machine.rec` records (the multi-fill re-runs are not logged), runs
`accesscheck` on the table and compares at word granularity. Two kinds of disagreement:
* a race the interpreter reports (any tier, except the ones it calls benign) where the Lean
  check accepts every byte of the word: a wrong verdict;
* a word the Lean check rejects where the interpreter compared no pair (`Machine._conflict`):
  a missed race, unless the word's record list was full (`max_records_per_word`).

A SUSPECT write/write pair inside a threadgroup whose values are the same in a run where an
atomic returned a value from shared memory is not a disagreement when the Lean check accepts it
(`LastSame`): the interpreter keeps it SUSPECT because the values may differ in another
schedule. Memory is bounded: a launch logs at most 2^20 byte accesses (later threadgroups are
not compared; the summary says `partial`), and a launch whose single threadgroup passes 2^21
is not checked.

`tests/test_lean.py`: `test_access_sets_against_lean` runs it on regression fixtures
(`mlx4807_sort_partition`, `torch207900_int8pack_race`, buggy and fixed: no disagreement, and
Lean flags words exactly in the launches with a race); `test_lean_check_disagreements` gives
`_Log.check` tables with a wrong claim and a missed pair.

## Differential tests of the Lean evaluator

The Lean evaluator is linked to the Python interpreter (`tests/sem_ref`) by differential tests,
not by proofs. `tests/leandiff.py` exports launches the interpreter ran (tests, golden and
regress fixtures, airsmith programs) as self-contained cases: the AIR, the memory after setup
with its generated bytes marked, the threadgroups to run, and the interpreter's final memory,
findings, step counts and one thread's instruction trace. `python tests/leandiff.py compare
--exe CMD CASES` runs an evaluator on them and prints the first divergence per case. The case
format, the evaluator's command-line contract and the corpus commands are in
[leandiff.md](leandiff.md); `tests/data/leandiff/` is the committed subset (93 cases) and
`tests/test_leandiff.py` its test.

## Concrete evaluator (`Sem/Concrete.lean`, `Sem/EvalDriver.lean`, `LeanEval.lean`)

`Concrete.ops L ftz : Ops Priv` gives `Sem.Eval` real operations: integers from `Sem.Int`,
floats from `Sem.Float` (approximate families stay marked through `Ops.approx`), layout, GEP and
memory from `Sem.Layout` and `Sem.Mem`. Under the scheduler (`Sem.GroupEval`) the operations see
only a thread's private memory (`Priv`: a `Mem` whose ids start at the thread's `base`; any other
id is `Fault.unsupported`, never an alias). Shared memory is a `Mem` the scheduler reads and
writes as bytes (`Concrete.bytes`) through `Concrete.codec`, byte states included.

Model choices, each failing closed where it cannot decide:
- Calls with `undef` arguments run on zero (as `Machine.const_value` gives it) and the run is
  marked `undef`.
- `air.dot` follows `intrinsics._dot` (exact for float and half vectors of 2 to 4 elements,
  approximate otherwise); `simdgroup_matrix` fills, loads and stores on private memory follow
  `intrinsics._simdgroup_matrix`.
- Constant expressions (`bin`, `icmp`, `fcmp`, `select`) are evaluated by `Eval.constVal` with
  the same lane functions as instructions.
- GEP adds modulo `2^64` without an `inbounds` check (a pointer out of its allocation faults
  when used); pointers compare and convert to integers through the interpreter's address
  encoding (`Ptr.toAddr?`).
- A float min/max whose first operand is a constant and the second not is approximate (the back
  end swaps them, `intrinsics._hw_minmax`).
- `approx` is a static, conservative bound. The context rules of the interpreter (folded
  constants, fast division on index paths) are added by the finder (`Sem/ApproxRules.lean`,
  `leaneval --rcp`).

Nothing in `Concrete.lean` is proved (packed FP8/FP4/UE8M0 format conversions in
`Sem/PackedFloat.lean` have 13 audited theorems, and sound ULP enclosures in `Sem/SpecUlp.lean`
have 10 audited theorems). `lake exe leaneval` runs leandiff cases and `python tests/leandiff.py
compare` checks it against the interpreter.

## Taint noninterference (`TaintNI.lean`)

Generated bytes (inputs the recording did not capture) are tainted; a finding is DEFINITE only
if neither its condition nor the path to it is tainted.

**Model.** One thread runs a structured program over integer registers and memory cells
(allocation, offset): assignments with any binary operation and `select`, loads and stores
whose allocation is static (the pointer's root) and whose offset is computed, `check e` (a fault
when `e` is nonzero), sequences, branches and while loops. An out-of-bounds access logs a fault
and is dropped; execution goes on. The monitor's rules are tabulated in the file header: taint
follows data (`select` takes the condition's and the chosen operand's taint); a branch on a
tainted value taints the registers its region defines and the region's may-write set (the exact
cell when the address is untainted and uses no register the region defines, else the
allocation) and runs the region with the path taint set; a store through a tainted address
outside a region taints its allocation. The tainted-address rule also applies to an address
from an inbounds GEP that left its allocation (`tests/test_taint_memory.py::test_monitor_alone_follows_taintni`).

**Theorems.** `ni`: if the monitored run from `s₁` and a plain run from a state `s₂` that agrees
with `s₁` on every untainted register and cell both finish, the final states agree on every
register and cell still untainted, and every DEFINITE fault of the first run is a fault of the
second. `definite_fault_real` is the launch form: only generated cells tainted at the start.
`needs_termination`: "every valuation reaches the same fault" does not hold, because a loop
whose trip count is generated can run forever for another valuation. So the theorem is
termination-insensitive: the other run reaches the fault or does not finish.

**Limitations.** One thread; byte granularity, floating point (an opaque operation), atomics,
barriers and unstructured control flow are not modelled. The executable monitor on the full
instruction set is the next section's model; this file is not compiled into a checker.

## Taint monitor on the full instruction set (`TaintNIFull.lean`, `IR/CFG.lean`, `Sem/Shadow.lean`, `Sem/Rules.lean`)

**Model.** One function as a CFG: blocks with phis, a body of `op d k args` (any primitive
operation `k` of a semantics `Sem`: a result, an undetermined result the run's oracle picks such
as `freeze` of undef or an approximate operation, or a fault), `load`, `store` (byte memory
through `enc`/`dec`) and a terminator (`br`, a multi-way `cond`, `ret`, `unreachable`). Poison,
undef and garbage are values of the semantics; a fault stops the thread. The monitor (`mstep`)
keeps a shadow per register and byte; `Mon` gives the shadow operations and `View` what they must
satisfy (`agree sh v w`: two runs may hold `v` and `w` where the shadow is `sh`). A branch on a
non-exact condition with an untainted path taints the registers its region defines and the bytes
the region may write (`regionTaint`: the exact address when the pointer is exact and the region
does not redefine it, else the allocations of its roots, else everything) and sets the path
taint until the junction; a store through a non-exact address taints the root allocations of the
pointer (`addrTaint`). Nested tainted branches change nothing. Roots come from a table that must
be closed under the instructions that make pointers (`RootsOK`), regions from a table that must
be closed (`RegionsOK`; `CFG.closedB` checks each region).

**Theorem.** `ni`: the monitored run reaches a fault it flags DEFINITE from an untainted path; a
plain run from a state that agrees on every exact register and byte and satisfies the root
invariant, with any oracle, ends at the same fault, at an earlier fault, or never ends. Proof
idea: run 2 moves in lock step while the path is untainted; at a tainted branch it is
fast-forwarded to the junction (`region_run`), and when run 1 arrives there the frame conditions
give agreement again (`arrive`). `Rules.ni_join` instantiates it with the level monitor
`joinMon`: a result is exact when its operands are and it is determined; generated bytes (`gen`)
and approximate operations (`apx`) are two classes, and the theorem covers both at once: every
refill of the generated bytes and every value the GPU returns for an approximate operation.

**Executable monitor** (`Sem/Shadow.lean`). Levels `exact`/`apx`/`gen`/`both`; poison-like values
`Bad` with their kind (`overflow`, `undef`, `gepOob`, `uninit`, `inactive`, `stale`, `race`),
line and own taint; per-element shadows `Shd`; transfer functions for every `IR.Syntax.Op`
(`opSh`, `selectSh`, `freezeSh`, `mulSh`, vector and aggregate ops); byte shadows as `UInt64` bit
sets (`MemSh`); `FnInfo` (registers, checked regions, may-write descriptors and roots of a
function); `Path` (path taint with the frame of the branch). `Sem/Rules.lean` decides the tier of
each fault from them. `tests/test_lean_shadow.py` runs `lake exe shadowcheck` and compares
post-dominators and regions of random CFGs with `compile.FnCompiler.compute_ipdom` and
`FnCompiler.region`, and byte shadows of random store, may-write and load sequences with
`Machine._write_leaf_state`, `Machine._taint_bytes` and `Machine._leaf_shadow`.

**Limitations.** One thread, one function: calls, other threads and barriers are not in the
model (the executable monitor treats a call to a defined function as a write anywhere).
`joinMon` is coarser than the executable shadows: `selectSh` (only the chosen operand) needs a
`View` whose agreement is finer than equality, so it is tested, not proved; `mulSh`, the
finder's narrowed reads (`Finder.partShadow`) and the poison-like value's own taint are proved
against `bitsView` and `TagAgree` ("Soundness of the monitor's DEFINITE", "Soundness of the
finder"). Exact may-write addresses are used only when the pointer register is not defined in
the region (the interpreter also follows chains of pure region instructions), so Lean taints
more there. Where no path reaches the exit there is no junction: the region lasts until return.

## Taint monitor in the evaluator (`Sem/Monitor.lean`, `Sem/MonitorDriver.lean`, `MonitorCheck.lean`)

`Monitor.mstep` runs one `Eval.step` (unit hook, so the plain run is unchanged:
`step_hook_irrelevant`) and updates the register shadows (`TSh`), the byte shadows (`MemShs`,
one `MemSh` per allocation) and the path (`Path`) from the instruction it ran and the values it
produced. At a fault, and at each use of a poison-like value, it reports a `Finding` with the
tier `Rules` gives (`oobTier`, `divTier`, `divOverflowTier`, `unreachableTier`, `badUseTier`). It
follows `Machine.check_access`, `report_div`, `report_bad`, `branch_shadow`, `do_ret` and
`taint_line_writes`; the module docstring lists the model choices.

**Proved.** A DEFINITE finding holds its basis: the path was untainted and the deciding shadow
exact (`finding_definite_holds`). Scalar, vector, aggregate, `mfast`, flat `MemSh`,
`loadSh`/`storeSh`/`callWrites`, and `CollSh` shadow rules are proved in `Sem/ShadowSound.lean`,
`Sem/MemShadowSound.lean`, and `Sem/MonitorDriver.lean` ("Soundness of the monitor's DEFINITE").
**Tested only:** executable root/may-write tables, calls/frames, and `MemSh` overlay mode.

**`monitorcheck`.** `lake exe monitorcheck [--math FILE] [--rcp FILE]` reads launch directories
("Verdict input" below) or `tests/leandiff.py` case directories on stdin, runs their
threadgroups with `Sem/Concrete.lean`'s operations (including `llvm.memcpy`/`memset`, function
constants, absent, nil and unbound buffers) and prints per case its findings (kind, line, tier)
and the traced thread's value tags. How it handles what the interpreter's setup provides:
- **Views of one MTLBuffer** (logical lengths, or one buffer bound in two address spaces) are
  allocations of their own sizes that pass every write on to the others where they overlap
  (`MonitorCheck.Peers`): bytes and byte shadows of stores, `memcpy` and `memset`, and the
  shadows of any allocation a step may have tainted (when two views changed in one step, all of
  them become unknown).
- **Pointers the host stored** (argument buffers) are stored in this run's encoding; a load of
  the pointer at its 8 bytes reads it with the holder's shadow, another load inside those bytes
  reads the GPU address the host stored (unknown when the case lacks it), and a store, atomic or
  call on them ends the run (`MonitorCheck.Slots`).
- **Raw GPU addresses** (`2^32 <= x < 2^48`) in a load, store, atomic or call are moved, for that
  step only, to the allocation whose recorded `gpu_address` range holds them
  (`MonitorAddr.gaSubst`, `gaSubst_ptr`); one in no range stays raw and its access ends the run.
  The GEP that formed it is exact only inside a recorded range (`Env.nonres`).
- **Textures** are answered as the replay answers them (`MonitorCheck.texAnswer`): size queries
  exact; a texel of a read-only buffer texture exact when its bytes are still the launch's and
  their shadows exact; any other texel or sample unknown; a writable texture made from a bound
  buffer ends the run.
- **Scheduling** follows `Machine.run_tg`: threads in index order until they end or wait;
  SIMD-group collectives first (shadows as `intrinsics._collective_impl`: reductions and votes
  join their lanes' shadows, scans the lanes' up to this one, data movement the source lane's or
  an inactive-lane read), then threadgroup barriers. After an out-of-bounds access or a scalar
  division by zero a thread goes on as the interpreter's does (a load or division gives an
  unknown value, a store writes nothing); after another fault it stops.
- **Atomics** are computed as the interpreter computes them, in its order
  (`MonitorCheck.atomicDo`), so a spin-wait on a flag an earlier threadgroup set ends as there;
  their results and the bytes they wrote stay tainted (the value is the schedule's), so no
  DEFINITE finding rests on them. Whether the threadgroup that sets a flag runs first is the
  replay's question ("Spin-waits on other threadgroups").
- **`simdgroup_matrix`** fills, loads and stores are computed element by element
  (`MonitorCheck.matRun`; an element address is exact only when pointer, origin and stride are,
  `matAddrSh_clean`). A product is the replay's (`Combine.mmaAll`) when `--math` gives the GPU's
  tables, which `monitorlean` passes when cached; without them its results are tainted
  (`unknownSh`, `unknownLvl_inexact`).
- **Approximation rules.** `ApproxRules.rules` (`Sem/ApproxRules.lean`, shared with the finder)
  mirrors the interpreter's measured rules for what Apple's back end folds (`udiv`/`urem` of a
  large known dividend, `mad_sat` with a known zero, `popcount` of a computed all-ones value,
  `copysign`, contracted `fadd`, half division, denormals next to folded constants, ...) through
  `Env.approxAt`, never less approximate than the interpreter. A fast-math `fdiv` on an index path
  is `x * rcp(y)` with the GPU's measured reciprocal table (`Sem/FastDiv.lean`, `--rcp`; the
  interpreter's `tests/sem_ref/fastdiv.py`); without the table those divisions stay approximate.
  With `--math FILE` (`Sem/MathTab.lean`) the tabled math calls are computed from the tables and
  `MathTab.markProg` clears the approximate mark where `MathTab.exactAt` decides, the
  interpreter's `_tab_exact` rule; `monitorcheck --math FILE --eval` prints the models' results
  for `tests/test_lean_mathtab.py`.
- An uninitialised threadgroup read is decided at the end of the threadgroup and dropped when
  two threads accessed one of its words in one barrier interval, one writing (a race symptom, as
  `Machine.finalize_uninit`; `Monitor.Races`); a stale byte copied to a buffer's slack is not
  reported, and an `oob-tensor` read is `oob-annotated` when the program declared the extent
  (`Monitor.reportable`).
- A construct it does not cover ends the run there: `cut` says why, and the findings are those
  of a prefix of the interpreter's run. What it does not compute is unknown (`unknown` says
  what), and what depends on it is SUSPECT.

`tests/test_lean_monitor.py` compares with the interpreter on the committed leandiff cases and
asserts that Lean never tags a value exact that Python does not, and that there is no tier
disagreement and no Lean-only finding.

**Verdict input** (`airlean/monitorlean.py`). Stage B's DEFINITE findings of the kinds the
monitor decides (`monitorlean.MONITORED`: out of bounds, division, poison-like uses) are checked
by it. The launch is written as the trimmed AIR, its dispatch line and the run's threadgroups (up
to the last witness's, at most `monitorlean.MAX_THREADGROUPS` = 256; inputs up to
`monitorlean.MAX_BYTES` = 128 MiB), seed and options; `monitorcheck` builds the case memory from
them as the interpreter's setup does (`Rec/Case.lean`), and Lean's tier for the same kind and line
goes to `details.lean_monitor` (`definite`, `suspect`, `not found` or `unchecked: why`). The
finding stays DEFINITE only when Lean's run gives it DEFINITE too. A Lean SUSPECT or missing
finding where the run was complete is a disagreement, an AIRLean bug: a tool failure (exit 4;
`leanexe.Mismatch` under pytest). A finding Lean could not check (no case, or a partial run that
did not decide it) becomes SUSPECT with the reason (`lean_monitor_lowered`). A missing or stale
`monitorcheck`, a crash, an unreadable answer or an `error` answer stops the run (exit 4); a
construct it does not model is `unsupported`, not an error. A launch the finder decided by the
monitor's steps alone needs no second run ("The monitor after the finder").

**Not provided by `Eval`.** `Ops.approx` is asked per instruction before it runs, so a float
operation approximate only for some operands cannot say so (`Env.approxAt` works around it). A
`Hook` receiving each instruction's operands and result would let the monitor be a hook instead
of re-reading the instruction before `step`.

## Soundness of the monitor's DEFINITE (`Sem/MonitorSound.lean`)

A DEFINITE finding of the monitor (`monitorcheck`, and the stage B finder `Sem.Finder`) claims a
fault for every content of the bytes the recording did not capture, every value the GPU returns
for an approximate operation, and every content of garbage: uninitialised, inactive-lane, stale
or racing data and undef.

**The run is the concrete run.** `mstep_o`: a monitored step's evaluator outcome is `Eval.step`'s
with the unit hook (any hook, `Eval.step_hook_irrelevant`), or a stop for a function without a
CFG. So a fault the monitor reports happened in the concrete evaluator for the inputs the run
used: the recorded bytes and the run's fill.

**Every other run reaches it, in the model.** `bitsMon` is `TaintNIFull`'s monitor with the
evaluator's scalar shadows (`Sh`): results are joined with `Sh.join`, a value is exact only when
its bits are the same in every run (`Sh.bitsExact`: an exact level and no poison-like value of a
kind whose bits vary, `Kind.varies`, or whose presence is tainted), and a fault depends on the
operands `Deps` names (a division by zero on the divisor alone). `bitsView` meets
`TaintNIFull.View`'s obligations for every semantics, and `ni_bits` is `TaintNIFull.ni` for it:
two runs need to agree only where bits are exact, so garbage may differ. The evaluator's rules
refine it: `join_bitsExact`, `resSh_refines_bits` and `scalarSh_refines_bits` (scalar
arithmetic, comparisons, casts, GEP and pure calls on scalar operands), `mulSh_bitsExact` and
`fmaSh_bitsExact` (products), `freeze_refines_bits`; and `finding_definite_bits`: a DEFINITE
out-of-bounds or null access, division by zero, `sdiv` overflow or `unreachable` has an
untainted path and deciding shadows with exact bits, the condition under which
`TaintNIFull.mstep` flags the fault DEFINITE with `bitsMon`. `gepOob_join_uninit` pins that a
`gep-oob` pointer moved by garbage is not exact.

**Poison-like uses.** `TagAgree`: an untainted poison-like shadow means a poison-like value of
its kind in both runs, a clean exact one a value that is not poison-like. Joins keep it for any
operation whose result is poison-like of its first poison-like operand's kind (`join_tagAgree`),
an approximate result promises nothing (`approx_tagAgree`), and a DEFINITE use (`Rules.badUseTier`:
address, divisor, branch over device writes, store to device memory) uses a poison-like value in
both runs (`badUse_tag`).

**Evaluator model (`Sem/EvalModel.lean`).** `evalSem` builds a total `TaintNIFull.Sem` instance
directly from `Eval` and `Concrete.ops` (encoding each byte with its `(data, state)` pair so
typed loads and stores round-trip losslessly, leaving approximate operations, `freeze` of
poison/undef, and non-provenance undef reads to the oracle, and keeping exact provenance on
non-approximate `gep`, pointer casts, and `select`). `evalSem_ok` proves `TaintNIFull.SemOK`,
`evalDeps` proves `MonitorSound.Deps` (division by zero depends only on operand 1, `sdiv` overflow
on operands 0 and 1), `regions_ok` discharges `TaintNIFull.RegionsOK` via `IR.CFG.regions` and
`IR.CFG.closedB_iff`, and `rootsOKB_iff` verifies a decidable root-table checker for
`TaintNIFull.RootsOK`. On the single-function, private-memory, no-call/no-alloca/no-sync fragment
(`ProgSim`, `yieldShared = false`), `eval_step_sim` and `eval_run_reach` prove that concrete
`Eval.run (Concrete.ops L ftz)` runs simulate `TaintNIFull` under `evalSem` and `evalOrc`, and
`eval_ni_bits` / `eval_ni_concrete` instantiate `MonitorSound.ni_bits` end-to-end: any DEFINITE
fault reached by `bitsMon` implies every terminating run from an exact-agreeing state (under any
oracle) reaches that fault or faults earlier.

**Vector, aggregate and fast-path shadows (`Sem/ShadowSound.lean`).** `Shd.summary`, `Shd.map`,
`Shd.isExact`, `Shd.clean`, `Shd.join`, `markNew` and `insertValueSh` are total. With recursive
`Shd.allBitsExact` and lane-wise relational agreement `ShdAgree` (matching `bagree` on scalar
`.one` and element-wise on `.many`):
- `shd_clean_bitsExact`, `shd_summary_bitsExact`, `shd_map_not_bitsExact`, `shd_raise_not_bitsExact`,
  `shd_approx_not_bitsExact`, `shd_join_bitsExact`, `markNew_bitsExact`, `opSh_bitsExact` and
  `freezeSh_bitsExact` prove every vector/aggregate combinator preserves exactness and never turns
  an inexact input exact.
- `selectSh_agree` (both scalar and vector `select`), `extractElementSh_agree`,
  `insertElementSh_agree`, `shuffleSh_agree` (matching `Eval.shuffleVal`), `extractValueSh_agree`
  and `insertValueSh_agree` prove lane-wise soundness against `Eval`.
- `opndCode_lt4` and `fastLvl_spec` prove the fast path `mfast`: whenever it fires, `ts.path.high = false`,
  every operand is a clean scalar `.one s` with `s.bad = none`, and `codeLvl (fastLvl ...)` equals
  the exact `Lvl.join` of operand levels.

**Memory and collective shadows (`Sem/MemShadowSound.lean`).** `fillBytes`, `scanGo`, `setGo`,
`setBlocks`, `LTree.shift`, `LTree.span`, `loadSh` and `storeSh` are total. On flat memory shadows
(`MemSh.ov = none`, the monitor and serial finder path):
- `byteAt_fillBytes`, `byteAt_setBytes`, `scanBytes_spec`, `pagedScan_spec` and `pagedSet_spec`
  specify the byte-array and paged operations; `memSh_store_byte`, `memSh_load_bitsExact`,
  `memSh_exactIn_iff`, `memSh_taint_inexact` and `memSh_store_load_bitsExact` prove `MemSh`
  stores, loads, exactness queries and range tainting.
- `leafFast_eq_load`, `loadSh_bitsExact`, `storeSh_sound` and `callWrites_sound` prove typed
  loads/stores and `memset`/`memcpy`/`frexp` writes.
- `collShs_reduce_bitsExact`, `collShs_scan_bitsExact` and `collShs_mma_bitsExact` prove `CollSh`
  for SIMD-group reductions, scans and `simdgroup_matrix` multiply-accumulate.

**Assumptions.** Outside the single-function concrete fragment of `EvalModel` (and the per-operation
theorems above), the end-to-end link across calls, allocas, `MemSh` overlays, and executable
root/may-write tables remains tested by the differential tests (`tests/test_lean_monitor.py`,
`tests/test_leanstageb.py`, `python tests/leandiff.py compare`).

**Not proved, per instruction class** (tested by those differential tests):
1. Shadows more exact than the join, justified by measurement or the interpreter's layout:
   `ptrtoint` bits a buffer's alignment fixes and pointer differences in one allocation, pointer
   comparisons (`addrExact`), the `inbounds` GEP's `gep-oob` mark (`inside`), divisions exact with
   the reciprocal table (`FastDiv`), the approximation rules (`ApproxRules`).
2. `MemSh` parallel-TG overlay mode (`MemSh.ov = some _`); the proofs above cover flat mode
   (`ov = none`).
3. Regions and may-write sets as executed (`taintDescs`, `taintRoots`,
   `FnInfo.regionWrites`); the model's `regionTaint`, `addrTaint` and `RootsOK` are proved and
   `CFG.closedB` checks every region, but the executable root and may-write tables are not linked
   to them.
4. Calls, returns and frames (`Path.ret`), and full end-to-end induction over `mstep`.
5. The threadgroup's remaining runtime pieces: `RaceDet` and uninitialised
   threadgroup reads decided at the end (`Races`) (`fnext` and `Tensor` parametricity are proved
   in `Sem/FinderSoundFnext.lean` and `Sem/Tensor.lean`).
6. Poison-like uses over a run: `TaintNIFull` has no "use of a poison-like value" fault, so
   `badUse_tag` is per use, not a theorem over runs.

## The evaluator as a stage B finder (`Sem/Finder.lean`, `Sem/EvalDriver.lean`, `LeanEval.lean`)

`Finder.runTg` runs a threadgroup with the scheduler of `Sem.Group` (threads in index order,
each until it waits, as `Machine.run_tg`) and evaluator threads whose every step goes through
`Monitor.mstep`, and reports the findings the interpreter reports for the launch: out of bounds
of shared memory and of a thread's `alloca` (a load gives zero, tainted; a store is dropped),
division by zero (zero, or `INT_MIN` for `sdiv` overflow), `unreachable`, poison-like values at
an address, a divisor, a branch over device writes or a store to device memory (`uninit-read`,
`inactive-lane-read`, `oob-tensor`, `int-overflow`, with where the value was read), and barrier
divergence. One finding per kind and line, the first witness, as `Machine.add_finding`. It is
stage B's only engine (`airlean/leanstageb.py`); the interpreter is the tests' reference. The
finder only proposes: the tiers are the monitor's and the witness replay's ("Soundness of the
finder").

**The interpreter's tiers or nothing.** The monitor is at least as tainted as the interpreter, so
the finder mirrors the interpreter's refinements where the interpreter is more exact: address
bits the GPU shares with the interpreter (`_addr_bits`, `_addr_exact`), region writes through
addresses the region computes (`_scratch_eval`), and the approximation rules (fast fp32
divisions with the GPU's reciprocal table, `leaneval --rcp`). SUSPECT findings carry the
interpreter's `taint_fallback`; the may-write budget counts as Python's `mw_bytes`.

**Unbound buffers.** A used buffer argument the recording neither binds nor lists in
`nil_buffers` is null, as on the GPU, but Metal does not say what an unbound index holds, so an
access through it is SUSPECT ([findings.md](findings.md)). The finder decides by the address
operand's static roots (`Finder.unboundFnd`): with roots that name exactly that argument, the
interpreter's out-of-bounds read or write of `unbound buffer(i)`; with unknown roots, a parameter
of another function or several candidates, a SUSPECT null access; only a null from
`setBuffer:nil` or a constant stays DEFINITE (`unboundFnd_definite`, `null_access_definite`).
`monitorcheck` applies the same rule, and the witness replay never confirms a claimed fault in an
unbound buffer.

**Approximation rules.** `Sem/ApproxRules.lean` mirrors the interpreter's operand-dependent
approximation rules (`compile.py`, `intrinsics.py`) instruction by instruction: a rule is `none`,
`always`, or conditions tested on the operand values at each step (`approxAt`), on every vector
lane. Its static tables mirror `loaded` and `folds` (depth 8, through `_mem_root` and
`_alloca_stores`), `_narrow_values` and `minmax_const_operand`. The rules cover udiv/urem of a
large dividend, `mad_sat` of a zero, popcount of all ones; min, max and clamp ties and saturate
nests (also the `fast_` and `precise_` forms); fp32 next to folded values (a denormal operand or
result under ftz); conversions to half; narrow `sqrt`/`rsqrt` operands; the bits or sign of an
arithmetic NaN. Where Lean cannot follow the interpreter's test it is more approximate, never
less (every NaN counts as arithmetic; static tie swaps, f64 conversions, `frexp`, `clamp` with a
-0.0 bound). `test_lean_engine_approximates_as_the_interpreter` checks each rule against the
interpreter.

**Races.** `Sem/RaceDet.lean` is the interpreter's race detector (`Machine.rec`, `_rec_word`,
`_conflict`): per 4-byte word of a tracked allocation the records of the accesses so far; a
conflicting pair is classified as `_conflict` does (same SIMD group ordered by a collective,
same-value writes, test-and-set flags, write/write pairs held to the end of the interval, two
threadgroups). Two-level happens-before clocks of atomics, fences and barriers (`HB`,
`St.syncAtomic`, `St.syncFence`, `St.barrier`): a pair ordered at the strong level is no race, at
the weak level a SUSPECT one (`hb: weak`); a read through relaxed atomics of another
threadgroup's write is `race-relaxed-flag`. A racing plain load gets the race's poison-like
shadow.

**Collectives.** `Sem/CollSh.lean` gives each lane's result of a SIMD-group collective the shadow
`intrinsics._collective_impl` gives it; `simdgroup_matrix` fragments have each lane's two
elements and 62 undef ones, as the interpreter's.

**Stored pointers and views.** Pointers the host stored (argument buffers, setBytes blobs) hold
the interpreter's addresses after its setup (`_setup_pointer_targets`); the case gives each
allocation the interpreter's id, else the launch is not taken. A raw GPU address
(`Finder.isRaw`) goes through the recording's address table to its buffer (`Cfg.gpu`, as
`translate_gpu_address`), or is SUSPECT `unresolved-pointer` / `non-resident` (`Finder.rawAcc`:
a load gives zero, tainted, a store is dropped); a GEP on one never leaves its allocation. Views of
one MTLBuffer (bound in the device and the constant space, logical lengths) read and write the
bytes of its device view (`Cfg.view`, `Cfg.viewOf`), whose accesses alone are recorded for races
(`Run.viewHolders`); a finding whose value came from another view, and an atomic, `memcpy` or
`memset` on a view, are not taken. `tests/test_leanstageb_stored.py` runs the pointer, sparse
and alias tests of the interpreter with both engines.

**What the finder computes as the interpreter does.** Poison keeps the wrapped bits an `nsw`
result has and the overflow message on its shadow (`pyBits`, `tagOvf`); a spin-wait parks its
threadgroup, which resumes when the polled bytes change, and one that nothing can wake runs on
for the spin budget (`FGrid.resume`, `finishStuck`; `occupancy-hang`, `nonterminating`); a
vector load of partly initialised bytes gets a shadow per lane; a `memcpy` of thread memory on
non-exact data taints what it copies (`taintCopy`); an access of an `alloca` after its function
returned is named so (`Acc.frees`); a GEP far outside its allocation is the interpreter's tainted
wild address (`gepFar`); a `ptrtoint` constant operand taints its result (`Cfg.ptrLines`);
PyTorch's two-word int64 atomic add is `atomic64-emulation`. A thread past its step budget runs
on to prove non-termination as `loops.prove_cycle` does (Brent's cycle detection over block
entries, loads only of memory no write of the kernel reaches, `writtenRoots`): a repeated state
is `infinite-loop` unless the launch wrote out of bounds, otherwise SUSPECT `nonterminating`,
and the launch stops there. A launch past `leanstageb.MAX_THREADGROUPS` = 4,096 threadgroups
runs its first 4,096 and says so in its notes.

**Sparse buffers** (`Sem/PyRandom.lean`, `Sem/Paged.lean`, `Sem/Sparse.lean`). A binding of
`runopts.SPARSE_FROM` bytes (256 MiB) or more is a page fill in the case (seed, element type,
multi-fill pattern, generated ranges, snapshot windows, tensor extent, page budget), not its
bytes. The finder keeps its data, byte states and shadow as `Paged` stores and fills a page on
first access as `Machine._fill_page` does: `PyRandom` is CPython's `random.Random` of the string
seed (SHA-512, MT19937 `init_by_array`, `random()`, `randint`) with `uniform(-1, 1)` rounded to
float, half and bfloat. Past `max_buffer_bytes` of filled pages the run stops as too large.
`Paged.flat_get` and `Paged.flat_setByte` prove a paged store reads and writes as its flat
bytes, `Sparse.load_eq` and `Sparse.flat_store` that its load and store are `Concrete.bytes`' on
them. `memcheck`'s `sha512`, `mt` and `page` commands are tested byte for byte against Python on
random pages (`tests/test_lean_sparse.py`); `tests/test_leanstageb_sparse.py` runs every buffer
sparse through both engines. A launch with a sparse buffer the case cannot page (a view of part
of it, sharing its bytes, stored pointers) is not taken.

**Tensor operations.** `Sem/Tensor.lean` is the interpreter's model of Metal 4 tensor
descriptors and MetalPerformancePrimitives `matmul2d` (cooperative and non-cooperative
destinations, plus Metal 4.1 `_v2` FP8/FP4/UE8M0 scale forms modelled as approximate) and
`convolution2d` (`tests/sem_ref/tensorops.py`): what each call reads and writes (a load out of
bounds is zero and generated), the values `run` computes (fp32 fused multiply-adds flushed on
their exact value as `tensorops.fma32z`, one rounding to the destination; integer sums modulo
2^32), the cooperative destination layouts, the shadows, and the interpreter's stops, among them
`convolution2d` forms that write outside their destination (a SUSPECT `oob-write`, then the
stop). A call runs whole when its thread is picked (`Finder.tensorStep`); a `run` waits at its
site as a collective and runs when its SIMD group fires, or, for a threadgroup scope, when only
such runs wait (`Finder.tensorFire`), after the check that its whole scope entered
(`tensor-op-uniform`, `tensor-op-scope`). Not modelled (the launch is not taken): a tensor
operation on a tainted path or with poison-like operands, thread memory reached through an
inexact address, a race on a tensor access, NaN elements, a threadgroup run while SIMD-group
collectives wait, or a `convolution2d` of more than 2^20 multiply-adds or of integer and float
elements together. Slices (`air.slice_private_tensor_private_tensor`) and element pointers
(`air.get_data_pointer_private_tensor`) are modelled in `Sem/Tensor.lean`. The witness replay
(`airlean-check`) decides `tensor-op` findings ("Textures, tensor operations and MPS kernels"),
gated behind `--preview`.

**Textures** (`Sem/Texture.lean`). The interpreter's texture model (`tests/sem_ref/texture.py`):
a texture argument is a handle, an allocation of no bytes, so each texture call is a call event
the finder answers (`Finder.texCall`). The case gives what the interpreter's setup makes of the
recorded entries (`FinderCase.textureArgs`, `LeanEval.setupTextures`): type, format, size, mip
levels, slices, and the allocation span a 2D texture is made from. Queries, `is_null`, `fence`,
`sample` and `gather` (zero, approximate), texture atomics, and reads and writes give the
interpreter's values, shadows and findings: a poison-like coordinate (SUSPECT), an access out of
range (SUSPECT `oob-read` / `oob-write`, message `texture.oob_message`), a poison-like stored
value, and intra-threadgroup texture races (`race-texture`, DEFINITE when exact and
witness-replayed; `simdgroup_barrier` divergence is checked by `simdBarCheck`). The
conversions are `texture.decode` and `texture.encode` bit for bit. A backed texel is exact when no
texture write and no tainted region may have written it, its bytes are exact and still the
span's bytes at the start (`texel_exact`). A tainted region whose may-write set holds a texture
write taints that texture (`Texture.atBranch`, as `Machine.taint_writes`). Not taken: a texture
the finder cannot identify, an unmodelled compressed format or shader type, a texel offset, a
poison operand, a NaN read or written where the interpreter's host floats drop its payload.
`tests/test_lean_texture_finder.py` runs every launch of `tests/test_sem_texture.py` and the
format conversions through both engines.

**What the finder does not take.** A run that meets a construct the finder does not decide as
the interpreter does stops with its reason (`leanstageb.NOT_TAKEN`), and the launch is not
analysed ("the Lean finder does not take it: ..." in the coverage block). Besides the cases in
the paragraphs above: a race on a compare-exchange's expected value, an atomic on non-exact data
or on a view, a `simdgroup_matrix` access of thread memory, a NaN read as an integer by a
`simdgroup_matrix` element load or a type without a layout, a write root of a non-terminating
loop at a raw GPU address or at a texture no buffer backs, an uninitialised read the evaluator's
byte states record where the monitor saw none, a finding in a static initialiser, a fast fp32
division without the reciprocal table (measured once on demand, `leanstageb.measure_rcp`), and
sparse stores the case cannot page. A call of a function outside the kernel's AIR (an indirect
call, an unset visible function table entry, a dynamic library's function) is not such a
construct: the interpreter stops the launch there too, so the finder stops it with the same
reason and keeps the findings so far (`Finder.outsideCall`, `stopMark`). A stage B time limit
stops the run between threadgroups (`time_limit_ms`); the finder may run `leanstageb.ASK_SLACK`
seconds past it inside a threadgroup, after which the launch is not analysed. Past the
interpreter's may-write budget the finder keeps tainting, so its findings keep the monitor's
tiers.

**The monitor after the finder.** A launch decided by the monitor's steps alone keeps its
DEFINITE findings as the monitor's without a second run (`leanstageb.monitor_said`). Every other
launch goes through `monitorlean.check` (`leanstageb.monitor_covers` says which): textures,
tensor operations, stored pointers, views or sparse stores that decided values beside the
monitor, a thread past its step budget or spinning out, a stopped run, a launch past
`monitorcheck`'s limits (`monitorlean.MAX_BYTES`, `MAX_STEPS`, `MAX_THREADGROUPS`), and a
`simdgroup_matrix` product without the GPU's math tables (`_mma_unmeasured`).

**Speed.** A step whose operands hold no poison-like value, on an untainted path, for an
arithmetic, comparison, cast, `select` or GEP, takes `Monitor.mfast`: `fastLvl` gives its level
as a byte code (join is bitwise or, `lvlCode_join`). `mpre` runs only before control transfers.
Registers, shadows and memory shadows are updated in place; memory shadows keep one state byte
per byte in a `ByteArray`. `leaneval` turns each GEP into one over nested byte arrays with the
same offset (`flatGeps`), whose arithmetic needs no big numbers (`FastGep`); a shufflevector's
mask is prepared once (`Sem.Shuf`); the fp32 `simdgroup_matrix` multiply-accumulate uses binary64
hardware arithmetic rounded to odd (exact for finite operands, as `tensorops.fma32`).

**Tests.** Beyond the monitor's theorems, `Sem/EvalDriver.lean`'s parallel-TG recheck
theorems, and the finder's own rules ("Soundness of the finder"),
the end-to-end differential link is tested: `python tests/leandiff.py compare` checks the findings (kind, tier,
line, witnesses and the facts of `verify.FACT_KEYS`) against the interpreter's
([leandiff.md](leandiff.md)), and `tests/test_leanstageb*.py` run the interpreter's tests through
both engines.

**Access sets for the inter-dispatch checker.** A case with the key `access` (`track`: the
allocations of the launch's MTLBuffers; `time_limit_ms`) is an access-set run
(`hazard.access.run_access`, launch set up in Lean by `Rec/FinderCase.lean`): every threadgroup,
the interpreter's sample first, until the time limit, and `Run.access` (as the interpreter's
`Machine.rec`) also marks each byte of a tracked allocation read, written or accessed
atomically, as exact or through a tainted address or path (`Finder.Hz`, `Run.hzRec`). `leaneval`
writes the masks and the final bytes and states of the written range next to the case (`hzOut`),
with whether the may-write budget was spent and the run timed out. Allocations listed under
`uninit` start uninitialised: `uninit-read` findings whose value comes from them are returned as
`unwritten` uses. A launch the finder cannot take has unknown access sets: its pairs stay
SUSPECT. `tests/test_hazard_lean.py` pins the run to the interpreter's (`tests/hazard_ref.py`) on
every leandiff case, plain and with every buffer seeded uninitialised: masks, run counts,
may-write, uses, races, and the final bytes (Lean may know fewer bytes exactly, never another
value); every access-set run of the hazard tests is checked the same way
(`hazard_ref.lean_diff`).

**SIMD access counts for `airlean perf`.** With `access.simd`, the access-set run also hands
every plain access of a tracked device allocation or of threadgroup memory to
`Sem/PerfFacts.lean`: per threadgroup, SIMD group, barrier epoch, line and direction, each
lane's accesses in order, at `MTLBuffer` offsets; a finished threadgroup is folded into eight
counters per (address space, line, direction) (SIMD accesses, lanes, 64-byte segments and their
minimum, threadgroup accesses with every lane on one word mod 32 and the most such words, groups
not formed, unshared segments). `airlean perf` prints them as `perf-access` notes: counts, never
a verdict. `tests/test_perf_lean.py` pins them to `tests/perf_ref.py`.

**Dead and no-op writes** (`PerfWrites.lean`). `airlean perf`'s other notes: `hazardcheck`'s
`perf_dead` answers the bytes a writer stored that a later operation of the same command buffer
overwrote before any read them (`deadWrites`: only known, complete sets without error or tainted
reads); `perf_noop` answers the bytes a launch stored that already held the stored value
(`noopBytes`). Python picks the launches and prints the notes. `tests/test_perf.py` pins both to
`tests/perf_ref.py` (`dead_writes_ref`, `noop_ref`) on random inputs. Facts, never a verdict;
nothing is proved.

## Soundness of the finder (`Sem/FinderSound.lean`, `Sem/FinderSoundFnext.lean`, `Sem/FinderSoundSh.lean`)

**What a verdict takes from the finder.** The finder searches; other code decides. A stage B
finding is DEFINITE only if the witness replay (`airlean-check`, `verify.REPLAYED_RULES`)
reproduces it from the finding's witness and, for the kinds in `monitorlean.MONITORED`, the
monitor keeps it DEFINITE; rules the replay does not take are SUSPECT (`findings.guard_tiers`).
Only the following is trusted:

| Finder output | Trusted for | Checked by |
|---|---|---|
| The DEFINITE tier of a `MONITORED` kind, when `leanstageb.monitor_said` stands for `monitorcheck` (`leanstageb.monitor_covers`: the run was monitored, not stopped or cut, no thread ran out of steps or spun, the launch is within `monitorcheck`'s limits) | that every run of the inputs the recording did not fix faults too (the replay checks the fault on the recorded run only) | the theorems below (`fnext_resOK`, `tport_defOK`, `tensorStep_defOK`, `tensorRun_defOK`, `runTgStep_defOK`, `runTg_defOK`, `flush_defOK`, `finalize_defOK`, `barrierCheck_defOK`, `simdBarCheck_defOK`) and "Soundness of the monitor's DEFINITE" (`ShadowSound`, `MemShadowSound`); `RaceDet` is tested only |
| Stage D's reference run: the bytes it gives class 1 (exact) and their values; class 2 (approximate only) | `verdictcheck`'s CONFIRMED of a wrong output | `untie_lane` for `DiffExec.untie`; the rest tested (`tests/test_diffexec_lean.py`) |
| The access sets of an access-set run: read, written and atomic bytes, exact or tainted; the final bytes and states of the written range; whether the run took every threadgroup, read generated bytes or spent the may-write budget; the uses of seeded bytes (`Finder.Hz`) | the inter-dispatch rules (`hazard/access.py`, `hazard/unwritten.py`) | `hzRec_sets`, `hzRec_mono`, `hzRec_exact_bit`, `access_hzRec`, `tport_hz_mono`, `runTgStep_hz_mono` for direct-mode masks (`log = none`); parallel-TG log mode and `hzOut` tested (`tests/test_hazard_lean.py`, `tests/hazard_ref.py`) |

Candidates only, which the replay or the inter-dispatch rules check again: the kind, line,
witness thread and threadgroup, the facts of `verify.FACT_KEYS` (allocation, offset, bytes, use
and other line, alignment), DEFINITE tiers of the kinds outside `MONITORED` (races, barrier
divergence, misaligned accesses, inactive-lane and never-written values, stale tensors: the
replay decides), every SUSPECT finding, and notes.

**Findings the finder makes itself** (`FinderSound`). Outside `Monitor.mstep` (whose faults are
`Eval.step`'s, `mstep_o`), the finder answers shared-memory accesses, null and raw GPU
addresses, misaligned and texture accesses, and converts the monitor's findings:
- `accessFnd_definite`, `nullFnd_definite`, `misFnd_definite`, `conv_definite`: DEFINITE only on
  the monitor's basis (`Monitor.Basis.Holds`, which `finding_definite_bits` makes "the same in
  every run"), except the use of a racing read's value, DEFINITE on an untainted path, whose
  tier is the replay's race. An access through null faults `nullDeref` in the replay's memory;
  `null_access_definite`: DEFINITE only when the null cannot be an unbound buffer argument's.
- `rawAcc_suspect`, `texFnd_oob_suspect`: an unmapped raw address and a texture out of range are
  never DEFINITE.
- `sharedAcc_replay`: a shared-memory access `sharedAcc` refuses is out of bounds in the
  replay's memory (`Mem.access`) and one it accepts does not fault there, given `SizesAgree`
  (the setup builds both tables from the case; tested).
- `add1_defOK`, `add_defOK`, `addAll_defOK`: every DEFINITE finding of the run's table was made
  DEFINITE by a rule (the table keeps one finding per kind and line and never upgrades one).
- `act_fault`, `act_stop`: a fault the finder does not answer ends the run with an error (no
  finding of the launch is used), and a call outside the kernel's AIR ends it as stopped, which
  `monitor_covers` refuses.

**The finder's own shadow rules** (`FinderSoundSh`). No exact value from an inexact input:
`taintOne_not_bitsExact`, `ptrSh_not_bitsExact`, `racySh_not_bitsExact`, `raise_not_bitsExact`
(a far GEP, a `ptrtoint` operand, a racing load, an atomic whose value the schedule picks,
`schedDep_rmw`). `partShadow_bitsExact`: the narrowed read of partly initialised bytes is exact
only when every bit the narrowing keeps is initialised and not generated, and then the narrowed
value (`partVal`) is the same for any two values that agree on those bits; `partVal_trunc`,
`partVal_and`, `partVal_lshr` and `partVal_ashr` (with `partOp_trunc`, `partOp_and`, `partOp_lshr`
and `partOp_ashr`) prove `partVal` is `Sem.Int`'s `trunc`, `and`, `lshr` and `ashr`. `untie_lane`,
`untie_spec`: stage D's `untie` makes an `fmin`/`fmax` exact only when no lane holds a NaN or a tie
between different bits, and then the result does not depend on the operand order or the tie rule.

**Access sets and the run loop** (`FinderSound`). In direct mask mode (`r.hz.log = none`, `HzValid`):
- `hzRec_sets`: for a tracked allocation (`r.hz.track.get? l.alloc = some size`, `n > 0`, not a
  constant view), every byte in `[l.off, min (l.off + n) size)` gets bit 1 (`taint = false`) or
  bit 2 (`taint = true`) set in `r'.hz.masks`.
- `hzRec_mono`: `Run.hzRec` never clears any recorded bit and leaves other keys and bytes outside
  `[l.off, l.off + n)` unchanged.
- `hzRec_exact_bit`: bit 1 (exact) is set at a byte only by a `taint = false` call.
- `access_hzRec`: `Run.access` records via `Run.hzRec` with `taint = s.rtaint` when `!s.quiet`
  (leaving `r.hz` unchanged when `s.quiet`) and preserves `HzValid` and `HzMono`.
- `tport_hz_mono`, `tport_defOK`, `tensorStep_hz_mono`, `tensorRun_hz_mono`, `tensorStep_defOK`,
  `tensorRun_defOK`: all three methods of `tport` preserve `HzValid ∧ HzMono` and `TSOK P`, lifted
  across `Tensor.anyCall`, `Tensor.runMatmul`, and `Tensor.runConv` via `Sem/Tensor.lean`'s
  free-monad preservation theorems (`TProg.exec_preserves`, `anyCall_preserves`,
  `runMatmul_preserves`, `runConv_preserves`).
- `fnextFuel_resOK`, `fnext_resOK` (`Sem/FinderSoundFnext.lean`), `flush_defOK`, `finalize_defOK`,
  `barrierCheck_defOK`, `simdBarCheck_defOK`, `runTgStep_defOK`, `runTg_defOK`,
  `runTgStep_hz_mono`, `runTg_hz_mono`: every move of `runTgStep` and the full fuel-totalized
  loop `runTg` preserve `DefOK P r ∧ PendingFndOK P r ∧ ThsOK P st` under pure rule-level
  obligations `RuleOK P` (with zero external hypotheses on `fnext` or `Tensor`), and preserve
  `HzValid ∧ HzMono` unconditionally.

**Not proved, per class** (tested by `tests/test_leanstageb.py`, `tests/test_lean_monitor.py`,
`python tests/leandiff.py compare` and the files above):
1. The step budget, spin/loop checks, and `RaceDet`'s internal race logic (every `fnext` and
   `Tensor` loop step is now proved to preserve `DefOK`/`PendingFndOK`/`ThsOK` and `HzMono`;
   `infinite-loop` is proved in `Check/Replay.lean` via `proveCycleReplay_confirmed`).
2. `MemSh` parallel-TG overlay mode (`ov = some _`) and `Hz` parallel-TG log mode (`log = some _`)
   and `hzOut` serialization (flat `MemSh` and direct `Hz` masks are proved above; any parallel-TG
   DEFINITE finding is rechecked sequentially by `LeanEval.recheckPar` with exit 4 on mismatch).
3. Stage D's classes (`LeanEval.dxViews`, `DiffExec.post`), beyond `untie`.
4. The `ptrtoint`, raw-address and paged tables of the setup (`Cfg`, `SizesAgree` for device
   buffers).
5. Atomic loads a later threadgroup's store may change: `schedDep` covers read-modify-writes;
   loads rest on A-REPLAY.
6. The remaining instruction classes of "Soundness of the monitor's DEFINITE", which the finder's
   DEFINITE also rests on.

## Stage D's reference run (`Sem/DiffExec.lean`, `Sem/EvalDriver.lean`, `LeanEval.lean`)

Stage D (`airlean/diffexec.py`) compares the GPU's output bytes with a reference run on the same
AIR. That run is the finder's (`Finder.runTg`) on the launch directory with a `diffexec` case key
(`diffexec.lean_run` through `leanstageb.ask`; a paged sparse buffer is refused), with what
`Sem/DiffExec.lean` adds through `Finder.Cfg.dx`:
- the approximations of stage D (`mark`, `coll`): float arithmetic, compares, selects and calls
  with fast-math flags that let the back end change the result, `llvm.fmuladd` of an inexact
  product, the back-end choices of [apple-gpu.md](apple-gpu.md) 4.4 and 4.5, float SIMD/quad
  sums, products and scans and `simdgroup_matrix` products;
- `untie`: a float `fmin`/`fmax` of a constant and a register that only `Concrete.swapsTie` makes
  approximate is exact when no lane holds a tie or a NaN and its operands are exact;
- the 'noapprox' run (`noapprox`): the approximate-only results of float `fadd`, `fsub`, `fdiv`,
  `frem`, calls and approximate conversions to half are exact; a byte not exact in the strict
  run and exact in this one is compared with a tolerance;
- Monte-Carlo runs (`mc_seed`, `mc_rel`): every approximate-only result of those operations is
  perturbed by a relative amount (and an absolute term for trigonometric and log calls) with a
  pseudo-random number from the seed, the threadgroup, the thread and its step (`mix`,
  splitmix64);
- the merged-load model (`round`): a load whose elements are aligned but whose vector is not
  reads from its address rounded down ([apple-gpu.md](apple-gpu.md) 3.4);
- the probes `stage_d_ref._caps` reads: the first branch on a non-exact condition over device
  stores or in a called function, the first write through a non-exact address, and the loads the
  model moved or could not move.

`LeanEval.dxViews` writes, per buffer allocation, the run's bytes (`dx<K>.data`) and a class per
byte (`dx<K>.cls`: 0 not written, 1 exact, 2 approximate with nothing generated, stale or
poison-like, 3 otherwise) from the finder's byte shadows. `diffexec.lean_run` cuts them into
bindings. Python keeps the GPU replays, the byte comparison, the Monte-Carlo tolerance and the
static caps (atomics, pointer fixups, tensor operations); `verdictcheck` decides the tier ("Verdict
rules") from Lean's expected bytes. No threadgroup starts after stage D's time limit
(`stop_after_ms`), so a long launch is compared on the threadgroups run, as a sampled one. A
launch the finder does not take is skipped ("lean: <reason>"), never compared by another engine.

**Tests.** Beyond `DiffExec.untie` (`untie_lane`, `untie_spec`), stage D's classification hooks
are tested rather than proved: `tests/test_diffexec_lean.py` runs Lean and the interpreter with stage D's
hooks (`tests/diffexec_ref.py`, kept as this reference) on stage D's test kernels (precise and
fast math, with Monte-Carlo runs), the merged-load kernels, the IR of the classification tests,
airsmith programs and the committed leandiff cases: the same written bytes; Lean exact only
where the interpreter is exact; the same values on the bytes both compare; the same caps,
findings and merged-load counts; a Monte-Carlo run moves no exact byte. Where Lean is more
approximate (the bits of every NaN; other `ApproxRules` cases) it compares with a tolerance, or
not at all, what the interpreter compared bit-exactly.

## The witness trace of `airlean explain` (`Sem/WitTrace.lean`, `Sem/EvalDriver.lean`, `LeanEval.lean`)

`airlean explain` prints the last instructions a finding's witness thread ran before the
finding. They come from the finder's run on the witness threadgroup and the partner's, with a
`trace` case key (`explain.lean_trace` through `leanstageb.ask`): the thread, how many steps to
keep and the finding (kind, line) that ends the run. `Finder.fnext` keeps the thread's steps in a
`WitTrace`; a step that made the finding is left out, as the interpreter reported it inside the
instruction before its hook ran, and a load's or an atomic's value is read when the scheduler
answered it. A collective, a barrier and a call of a defined function give no value. Values go to
Python as the interpreter held them: integer bits, float bits with their format, addresses
(`Ptr.toAddr?`), undef and poison as 0. A launch the finder does not take gets no trace, with the
reason in a note.

**Tests.** Not proved: a trace explains a finding, it decides nothing.
`tests/test_explain_lean.py` compares the trace with the interpreter's hooked run
(`tests/explain_reference.py`) on planted out-of-bounds reads and writes, races and uninitialised
reads, a loop whose fault is not the line's first run, a helper function, a barrier, an atomic
and a collective: the same lines, values and hit.

**`--patch`.** The advisory patch (`airlean/patch.py`) runs the original and the patched kernel
on stage B's engine (`leanstageb.run_dispatch`). Its bounds guard needs the element count of a
buffer argument: `leaneval --layout` answers it from `Layout.info` (`layoutFacts`), and
`tests/test_patch.py` pins it to the interpreter's layout on every GEP of the committed AIR.

## Recording reader and witness certificates (`Rec/`)

Lean reads the recording itself, so a checker takes its bytes from the recording and not from
Python's copy. The recording reader itself (`Rec/Recording.lean`, `Rec/Trace.lean`, `Rec/Case.lean`,
`Rec/FinderCase.lean`) is linked to `airlean/recording.py` by differential tests, while
cryptographic hashing (`Rec/Sha256Proof.lean`, 13 theorems), the 4-byte blob codec
(`Rec/Blobs.lean`, `unshuffle4_shuffle4`), witness-certificate provenance (`Rec/Cert.lean`, 4
theorems), and decider-certificate verification (`Rec/DeciderCert.lean`, 8 theorems) are proved
in Lean and audited in `AxiomAudit.lean`.

- **`Rec/Recording.lean`** reads a recording of every format version
  ([recording-format.md](recording-format.md)) as `recording.iter_dispatches` does: dispatch
  lines with their bindings, grid and threadgroup size; snapshot bytes from the line (base64),
  the blob store (`Rec/Blobs.lean`: records checked against their ids, manifests read by chunk,
  zlib decoded by `Rec/Inflate.lean`) or a GPU line; the kernel source; snapshot validity (start
  lines, `invalid` lines, `fmt`); GPU copies and the grid of an indirect dispatch from its copy;
  the candidate commands of an indirect command buffer call, kept only when the copied range
  holds them (`icbRan`, `icbEventKept`); the library manifest; the events file. The reader policy
  is Python's: a line that is not a JSON object is corruption unless it is the last one, which is
  dropped with a note. Values of a wrong JSON type that Python would accept (a bool as an
  integer, a negative count, non-strict base64) are refused. Files are read forward in bounded
  memory (`Rec/File.lean`). Tensor extents are read too: a binding's `extent` / `extent_src`, the
  meta file's `extent` lines ("torch-output", as `recording.attach_output_extents`), and the
  extents of a custom kernel's arrays from its call marks ("kernel-arg", `attachKernelExtents`,
  as `recording_ref.attach_kernel_extents`; a source in which a parameter match may depend on a
  non-ASCII character gets none). Python takes these extents from Lean (`hazardcheck`
  `kernel_extents`, theorem `KernelExtent.rows_sound`). Not read (no checker needs them): Python
  sites, linked functions, and the gap and counter checks of dispatch lines.
- **`Rec/Trace.lean`** (`readTraces`) reads the ordering trace of every process image for
  `hazardcheck`, with the gaps in each image's sequence numbers (from the meta file's start lines
  and `write-failed` notes). **`Rec/Launches.lean`** reads each dispatch line's key, threadgroup
  count and `skipped` for the coverage block ("Coverage claims"). **`Rec/Api.lean`** (`apiTable`,
  `residencyRow`) reads the table of the Metal API rules, and **`Rec/Observe.lean`** the recorded
  parts of the inter-dispatch questions: indirect commands, failed command buffers, host traps,
  launch rows, and the bytes a dispatch saw before it ran (`inputByte`).
  `tests/test_lean_rec_read.py` compares `recread trace`, `recread launches`, `recread obs` and
  `recread before` with the Python readers (`hazard.load_traces`, `apicheck.table`,
  `launch.launch_row`, `access._input_bytes`, `recording.meta_images`) on every events file and
  recording under `tests/fixtures` (and under `out/` when `AIRLEAN_OUT` names one), on random
  traces with lines out of order, missing or noted as lost, and on one case per reader rule
  (refusals alike).
- **`Rec/Case.lean`** (`Case.build`) makes the taint monitor's case from a launch directory
  (`monitorlean.write_launch`) as `Machine.setup` makes it: one allocation per bound
  `MTLBuffer` with views for logical lengths and windows, `setBytes` blobs, absent buffers
  (function-constant guards) and nil bindings; the recorded bytes, generated bytes for the rest
  (the interpreter's Mersenne Twister, consumed in the setup's order), stale bytes past a
  tensor's extent; the buffers stored pointers reach, the GPU address ranges and the
  non-resident ones; the pointer fixups; the bytes of textures made from buffers. A launch the
  interpreter's setup refuses is refused (`unsupported`). `tests/test_lean_case.py` compares
  `monitorcheck --case` with `leandiff._case(aliasing=True)` field by field and byte for byte
  (except the 8 bytes of a stored pointer, which the monitor rewrites) on the committed leandiff
  cases with exact and generated bytes, hand-made launches and the launches of the pointer, view
  and texture tests. Checks that only refuse stay in Python (`monitorlean.no_case`).
- **`Rec/FinderCase.lean`** (`FinderCase.build`) makes the Lean finder's case from the same kind
  of launch directory (`leanstageb.ask` for stage B; the access-set runs; stage D's reference run,
  `diffexec.lean_run`; the NaN and precision searches, `nanlean.observe`). It is `Case.setup` with
  sparse stores: an `MTLBuffer` span of `runopts.SPARSE_FROM` bytes or more is filled by pages
  when bound whole and alone without stored pointers or resources, and the launch is refused
  otherwise. Stored pointers are written into their holders in the finder's own allocation ids
  (`LeanEval.writeSlots`). With its answer `leaneval` returns the setup (allocations, bindings,
  non-resident ranges, notes, threadgroup memory), which is what `leanstageb._finding`'s messages,
  `hazard.access` and stage D need (`leanstageb.Launch`), so none of them runs the interpreter's
  setup. The threadgroup sample is `airlean/sampling.py`'s. `IR/Diverge.lean` (`divergentLines`,
  as `Machine.divergent_lines`) says whether a same-SIMD-group race is between two arms of a
  branch. `tests/test_lean_finder_case.py` compares `leaneval --case` with
  `leandiff._case(stored=True)` and `leandiff.setup_facts` on the same launches, paged sparse
  buffers and an access-set run's gaps.
- **`Rec/Sha256.lean`, `Rec/Inflate.lean`** are pure Lean (no FFI). `Rec/Sha256Proof.lean` proves
  13 audited theorems for SHA-256 (FIPS 180-4 `Ch`/`Maj`/`rotr` round identities, big-endian word
  packing, 32-byte digest length and hex invariants, and kernel-checked NIST test vectors).
  Inflate applies zlib's code checks (`inflate_table`) and also refuses a distance past the window
  the header declares (tested, not proved).
  `tests/test_lean_rec.py` checks SHA-256 on the NIST examples, block-boundary lengths and
  random inputs up to 3 MiB (whole and in pieces), and inflate against `zlib` on random, skewed,
  text and mixed content at every level and strategy, on streams with flipped or cut bytes (same
  content or both refuse) and on hand-made dynamic blocks with incomplete, over-subscribed and
  one-bit codes.
- **`lake exe recread dump REC...`** prints a canonical summary of every dispatch (key, kernel,
  grid, threadgroup size, library, source hash, per binding its sizes, validity and the sha256 of
  its bytes) and of every event. `tests/test_lean_rec.py` compares it with the same summary from
  `recording.iter_dispatches` on every recording the tests ship and on synthetic recordings for
  each reader rule (GPU copies and windows, validity, blob manifests, compressed, torn and changed
  records, torn and corrupt lines, newer formats, changed libraries, indirect grids, pointer
  targets); a recording one reader refuses the other must refuse.
- **`Rec/Cert.lean`, `Rec/DeciderCert.lean`** and `lake exe airlean-check CERT [--recording REC] [--math FILE]` check a
  witness or decider certificate (`airlean/verify.py`, schema version 2; version 1 is still read):
  the recording line at the certificate's byte offset and its sha256, the launch fields, that every
  witness thread and threadgroup lies in the launch, the fact's arithmetic (an out-of-bounds
  access outside a size the recording gives that binding; a launch-limit grid over 2^32-1
  threads along an axis), the sha256 of every input byte range with its provenance, `bitcode_sha256`
  for metallib certificates, and of the AIR file (`Rec/Cert.lean` proves `inputBindingOk_sound`,
  `tierFieldOk_v2_sound`, `metallibBitcodeRequiredOk_v2_sound`, `extentEntryDiffer_v2_missing`;
  `Rec/DeciderCert.lean` proves 8 soundness theorems for `fuzzcheck`, `observed`, `apicheck`,
  `hazardcheck`, and `overflowcheck` certificates). Inexact input bytes are accepted: the replay
  varies them. A launch-limit fact is then verified (exit 0) or refuted (exit 1); a stage B finding
  of any of the 22 rules Lean replays (`verify.REPLAYED_RULES`) is replayed ("Witness replay");
  anything else is "cannot check" (exit 3). `airlean verify` takes this verdict; without a current
  `airlean-check` it stops (exit 4). A kernel the target driver renamed in memory is certified
  under its recorded name and source, with `renamed_to` its name in the AIR.

## Witness replay (`Check/*.lean`)

`airlean-check` re-runs the witness threadgroup of a stage B finding with the Lean evaluator and
answers confirmed (`verified`), refuted or "cannot check". This section covers faults (out of
bounds, null and dead accesses, division by zero, `sdiv` overflow, `unreachable`, poison used as
an address, divisor or branch condition), races (including `race-relaxed-flag`, `race-texture`,
and `hazard-sem`), `simdgroup-barrier-divergence`, `non-resident`, `infinite-loop`,
`tensor-op-scope`, `tensor-op-uniform`, aliased buffer-backed texture writes, and the other
non-fault findings ("Races and the other non-fault findings").
Replay limits are configurable via `AIRLEAN_REPLAY_MAX_BYTES`, `AIRLEAN_REPLAY_MAX_STEPS`,
`AIRLEAN_REPLAY_MAX_MOVES`, `AIRLEAN_REPLAY_MAX_TRACE`, and `AIRLEAN_REPLAY_MAX_RELEASES`
(`airlean/verify.py`). `Check/Replay.lean`'s module comment has the full rules.

An analysis keeps a finding of these rules DEFINITE or CONFIRMED only when Lean confirms it
(`airlean/verify.py`); otherwise it becomes SUSPECT with `details.lean` saying why. A
refutation of a finding the search called DEFINITE is reported on stderr as a tool failure
(exit 4; `leanexe.disagree`): a likely AIRLean bug. Launches given in memory (no recording) are
written to a temporary recording for the replay (`analyze.launches_file`).

### Faults

- **Setup.** The claim comes from the finding's kind, rule and fact. The launch is built from
  the recording as `Machine.setup` builds it (globals, function constants and
  `[[function_constant]]` buffers, static initialisers, views of one `MTLBuffer`, argument
  buffers: "Aliased views and argument buffers"). The threadgroup runs alone under
  `Sem/Group.lean`'s default schedule (`Sem/GroupEval.lean`). A buffer argument the launch leaves
  unbound is an allocation of no bytes; one bound with `setBuffer:nil` is a null pointer.
- **Unknown input bytes.** Generated bytes, and inexact snapshots, take each fill of the
  certificate's `witness.fill` (`zero`, `ones`, `max`, as `machine._multi_fill`); the replay runs
  once per fill and must agree under every one.
- **Going past a fault.** A thread goes past a fault as the interpreter does: an out-of-bounds,
  null or dead load or atomic gives a tainted value, such a store is dropped, a division fault
  gives a tainted value, `unreachable` ends the thread. So the k-th fault of a threadgroup can be
  checked. The tainted value is poison, which here means "a value the replay does not know": it
  propagates without a choice, memory keeps it in byte states, and a use of it as an address,
  divisor or branch condition stops the thread. A fault the run reaches with operands that are
  not poison is therefore reached whatever those values are.
- **Verdict.** Confirmed only when the witness thread faults at the finding's line with the
  claimed fault (for an out-of-bounds access also the same offset, size, width, direction and
  binding), and the fault is not a poison use while a thread met an unknown value. Refuted when
  the threadgroup ends without it, or the witness faults there with another fault, with no
  unknown value in play. Any choice for `undef`, `undef` handed to the scheduler other than by a
  store, an approximate value the replay could not make unknown (a call with a pointer operand),
  an inactive lane, barrier divergence or a fault the evaluator cannot go past is "cannot
  check". Theorem `Check/Replay.lean` `judge_confirmed`.
- **Machine.** The replay is generic over `Check/Machine.lean` (thread-private memory, shared
  memory and a codec, as `Sem/GroupEval.lean` runs evaluator threads). `airlean-check` uses
  `Check.Machine.concrete`: `Sem/Concrete.lean`'s primitives and codec, which `leaneval` tests
  against the interpreter, except where they read bytes never written. The replay gives the
  codec the shared allocations' sizes, so an access at a negative offset is out of bounds as
  `Machine.check_access` reports it.

### Unknown values and approximations

The same poison stands for every value the replay does not know (`unknowns`; theorems
`unknown_freeze`, `unknown_approx`):
- the result of a `freeze` of poison (a `freeze` passes its operand on);
- an approximate operation without pointer operands (`Ops.approx`: transcendentals, contracted
  adds). Collectives are left to the scheduler, which marks their approximate results;
- `undef` stored to shared or device memory.

Threads that returned do not block a barrier ([apple-gpu.md](apple-gpu.md) 1.4, documented and
measured), so returning early is no choice.

Approximate values by context (`approxNotes`, `approxOps`; theorems `approxOps_udiv`,
`approxOps_denormal`): what `Sem/ApproxRules.lean` makes approximate (half `x / c`, `1.0 / x` of a
narrow value, ...) is poison, and, more coarsely than the interpreter, so is every conversion to
half or bfloat, every `sqrt` / `rsqrt` and every float min / max / clamp. Rules that depend on
values are decided per lane, for every value: a `udiv` / `urem` dividend in
`[2^32 - 128, 2^32)`, a zero `madsat` multiplicand, a `popcount` of all ones, an fp32 denormal
operand or unflushed result, a `bitcast` of a NaN an operation can give (`arithNaN`). Such a NaN
stored to memory is stored as poison (except in the two-run differential, A-REPLAY). Every value
the interpreter marks APPROX is unknown in the replay. A fast fp32 `fdiv` stays approximate: the
replay takes no reciprocal table (`airlean-check` takes `--math`, not `--rcp`), so a fault that
rests on one is SUSPECT ("SUSPECT by design").

**Measured math tables and sound ULP intervals** (`Sem/MathTab.lean`, `Sem/SpecUlp.lean`). With
`--math FILE` (the table file of `airlean/gpu/mathtab.py`, which `airlean verify` passes when it
was measured) the replay computes half `exp`, `log`, `sin` and the other tabled half functions,
and fp32 `fast_rsqrt`, `fast_sqrt`, `exp2`, `fast_exp2`, `fast_exp` and `fast_exp10` (with
`air.compile.denorms_disable` only), from the GPU's tables. `approxNotes` keeps a tabled call's
value exact only in contexts the back end does not rewrite ([apple-gpu.md](apple-gpu.md) 4.6):
its operand is computed, not another math call, for exp / exp10 not a product or a phi, and no
use is a division, a fast or reassociable product, a math call, a phi, a call of a defined
function or a private store. The interpreter's `intrinsics._tab_exact` is the same rule. Theorems
`ops_untabled`, `ops_tabled`; `test_measured_math_tables`. For untabled single-precision
transcendents, `Sem/SpecUlp.lean` (10 audited theorems) encloses results in sound ULP intervals so
ordered comparisons strictly outside the uncertainty band stay exact while straddling branches
stay unknown.

**Bytes never written.** A load of threadgroup bytes no thread wrote gives poison in those bytes
(`uninitPoison`), and the thread has made a choice, so no poison use is confirmed on it and no
verdict refuted. An atomic that reads such bytes is "cannot check" (`notedAtomic`). A private
load of bytes never written gives `undef` only in the leaves (scalars, vector lanes) that hold
them (`strictOps`), so a struct with unwritten padding has exact fields; a copy of it from private
to shared memory stores the undef bytes as poison (`copyUndefPoison`).

**A branch on poison whose paths rejoin** (`Check/PoisonBranch.lean`). A branch on poison or
undef stops the thread unless every path from it reaches one point `j` through instructions that
compute a register from registers only (`pureOp`: no memory access, event, call of a defined
function or integer division; a pointer-free call of a declared function, `pureCall`), branches
on known values, and branches on poison or undef (both edges), within 16 paths and 4,096 steps.
Then the thread goes on at `j` with each register some path writes joined: the common value where
all paths agree, poison (or undef) where they differ, lane by lane. Soundness: on the GPU the
condition is some bit, so the thread takes one of the explored paths; no path touches memory,
makes an event or faults (`step_pure`), so memory, the other threads and the schedule are the
same whichever path the GPU takes; a joined register is that value or unknown (`joinLeaf_cases`,
`join_cases`, `joinLanes_get`, `joinLeaf_self`).

### Dropped stores

A store the replay drops (out of bounds, null, dead, through a poison address, an atomic out of
bounds) may write any allocation on the GPU ([apple-gpu.md](apple-gpu.md) 3.1: neighbouring
sub-allocated buffers, read-only ones too; 3.2 for threadgroup memory), and may land before
another thread's load whatever order the replay ran them in. So a run in which a thread went
past one confirms nothing itself: the threadgroup runs again with every load, shared and private,
poison from the start (`unknownLoads`, theorem `unknownLoads_load`), and only a fault that run
confirms (one resting on no value read from memory) is confirmed. Its refutations and "cannot
check" stand. Calls on memory after a dropped store are "cannot check".

### Spin-waits on other threadgroups

A witness threadgroup that parks (every live thread polls bytes none of its threads changes) runs
again after every threadgroup launched before it (linear index order), each run alone to its end
with fresh threadgroup memory: the interpreter's order. That execution exists under A-OBE:
threadgroups launch in index order and resident ones make progress
([apple-gpu.md](apple-gpu.md) 1.3; `Progress.obe_terminates`), whatever the occupancy. At most
`releaseCap` = 1,024 earlier threadgroups run; past that the answer is "cannot check (limit)".
A flag only a later threadgroup sets stays "cannot check": with room for one threadgroup it is
never set (`Progress.obe_hang`), and how many fit at once is not bounded by the recording. So is
a spin the earlier threadgroups do not release, and one where an earlier threadgroup does not
finish alone, makes a choice, computes an unknown value or goes past a fault.

### Limits

A thread runs at most `stepCap` = 2,000,000 steps (the interpreter's `max_steps_per_thread`), a
threadgroup at most `moveCap` = 2^28 scheduler moves, calls nest at most `Prog.maxDepth` = 256
deep, and a spin-waiting witness waits for at most `releaseCap` = 1,024 earlier threadgroups.
Past any of them the answer is "cannot check" with a reason that starts `limit:`
(`test_recursion_past_the_call_depth_limit`, `test_step_limit`).

### `simdgroup_matrix` values

Without the GPU's measured tables the product of `simdgroup_matrix_8x8_multiply_accumulate` is
unknown (`mmaUnknown`: the two elements a lane holds are poison). With them (`airlean-check --math
FILE`) it is computed as the forward fma chain of `Combine.mma8`, measured bit-exact on M4 Pro
([apple-gpu.md](apple-gpu.md) 4.17), so a fault at an address read from a product can be
confirmed (`test_simdgroup_matrix_values`). Loads, stores, fills and the shape operands (pointer,
elements per row, stride, origin) stay exact. A matrix store hands the scheduler only the two
elements a lane holds (`matrixUndef`), and a store of poison elements to device memory writes
their byte states (`matrixPoisonStore`). So a fault whose address and condition do not rest on a
product is confirmed, one that does only with the tables, and a race through matrix stores to
threadgroup memory is decided. The taint monitor takes the same tables (`monitorcheck --math`),
so stage B keeps a value-dependent finding DEFINITE only with them.

### Aliased views and argument buffers

**Aliased views.** The interpreter keeps one store per `MTLBuffer`: views with logical lengths,
and one `MTLBuffer` bound in two address spaces (device and constant), read and write the same
bytes (`Machine._setup_args`, `_link_views`). The replay gives each view an allocation of its own
(its bounds, binding name and address space) and an alias to the allocation holding the
`MTLBuffer`'s bytes; `aliasMem` makes every shared access within a view's bounds there, so a
store, atomic, copy or `simdgroup_matrix` access through one view is seen through the others in
the scheduler's order. An access outside the view's bounds is the view's own and faults with
them. The race judge takes each access at the bytes it touches (`aliasItem`). Theorems
`aliasLoc_view`, `aliasLoc_out`, `aliasMem_load`. Soundness: the GPU has one copy of an
`MTLBuffer`'s bytes, whatever binding reaches them; so does the replay, and it keeps each
binding's own bounds for the out-of-bounds claim.

**Argument buffers.** The recorder lists every aligned 8-byte value of a binding's or a
`setBytes` argument's bytes that equals a GPU address inside a live `MTLBuffer`, with that buffer
and offset (`pointer_fixups`). The replay (`storedPointers`, as `Machine._setup_pointer_targets`)
gives the target `MTLBuffer` an allocation (the whole-buffer allocation of a binding of it, else
one from the recording's resource snapshot) and writes into the holder a pointer to the target
offset (a slot). `slotAt` (theorem `slotAt_load`): a load of exactly a slot's 8 bytes as a pointer
reads that pointer; any other load inside one slot reads the recorded bytes; one that also reads
other bytes gives poison; a store to a slot, or an atomic or call on its allocation, is "cannot
check". Soundness: a pointer load of those bytes gives the GPU the recorded address, which lies
at the target offset of the target `MTLBuffer`, so an access through it is in that buffer exactly
when it is within the allocation's bounds; read as an integer they are the bytes the host
stored. "Cannot check": a fixup the reader cannot read, a target not in the recording, not made
resident or bound only as views with logical lengths, a holder bound more than once, a pointer
outside its holder or the recorded bytes.

**GPU addresses** (`Check/GpuAddr.lean`). The recording gives each binding's and resource's
`gpuAddress + offset`. `gaTable` gives each whole-`MTLBuffer` allocation whose records agree the
GPU range `[lo, lo + max(alloc_length, offset + length))` (no table when two ranges overlap). An
access through a raw address (a GPU address the host stored without a fixup, or an integer made
a pointer) inside a range is made at `x - lo` of that allocation (`gaEvent`, theorem `gaPtr_raw`,
as `machine.translate_gpu_address`); outside every range it stays raw, which the memory model does
not follow ("cannot check"; so a read just past a buffer through a raw address is never
confirmed). `ptrtoint` (`gaOps`, theorem `gaAddr_some`) gives a raw address its own value, a
pointer into a range's allocation `lo + off`, and any other pointer (threadgroup or private
memory, a view, a buffer without a recorded address, `setBytes` data) poison, as does a
comparison of pointers into two allocations whose addresses are not both known; a run that used
such a value is never refuted. Soundness: an `MTLBuffer` holds the GPU addresses `[gpuAddress,
gpuAddress + length)` while the launch runs, and the buffers of one launch are live at once and
so disjoint. Not modelled: a pointer the kernel itself stores keeps the replay's encoding, so
read back as an integer it is not the GPU's value; views and threadgroup memory have no recorded
address.

Tests (`tests/test_lean_replay.py`): a read past a buffer through a pointer in a `setBytes`
struct, a buffer and a byte buffer is confirmed, as are writes indexed by a stored pointer read
as `ulong` and through a raw address without a fixup; `ptrtoint` confirms a claim for one
recorded address, refutes it for another and is "cannot check" without one; a read into a buffer
not made resident is not confirmed; stores and atomics through one view read through another, and
a write/write race through two views, are confirmed.

### Textures, tensor operations and MPS kernels (`Check/Texture.lean`)

**Textures.** The replay takes launches with textures and samplers bound, as the interpreter
does (`tests/sem_ref/texture.py`, [apple-gpu.md](apple-gpu.md#8-textures));
`Check/Texture.lean`'s module comment has the rules. A texture or sampler argument is a handle (an
allocation of no bytes) whose calls `Texture.answer` answers. Size queries and `is_null_texture`
are exact from the recording. A read is an unknown value, except a texel of a read-only 2D
texture made from a buffer the launch binds, in bounds, of an integer format read as `uint` /
`int` or a float format read as the shader type of its width: then it is one scheduler load of
the texel, known when its bytes are all initialised and unchanged since the launch's start
(`texel_known`), and its channels are little-endian (`exactLanes_uint`). `sample` and `gather` are
unknown. Writes to non-aliased textures change nothing the replay reads (`access_write`), while
writes to aliased buffer-backed textures are tracked via `Answer.store` so subsequent plain buffer
reads observe the modified bytes or taint. Not modelled ("cannot check"): what the interpreter
stops on (unbound or argument-table textures, unmodelled compressed formats or shader types, texel
offsets). Soundness: an out-of-range texture access is defined (MSL 2.2), so no texture
fault is ever claimed; every value not derived from the recorded bytes is unknown. Assumed: a
texture shares memory only with the buffer it was made from (the recorder does not see textures
placed in a heap over a buffer). The taint monitor answers texture calls by the same rules
(`MonitorCheck.texAnswer`). Tests: `tests/test_lean_texture.py`.

**Metal 4 tensor operations.** The replay wires `Sem/Tensor.lean` into `Check/Replay.lean`
(`replayPort`, `replayLoop`, `judgeTensorScope`, `judgeTensorUniform`), handling tensor descriptors
and MetalPerformancePrimitives `matmul2d` and `convolution2d` ([apple-gpu.md](apple-gpu.md) 7).
Non-`run` calls execute through `Tensor.anyCall`; `run` calls check execution scope
(`tensor-op-scope`), coordinate collective arrival across the scope (`tensor-op-uniform`, confirming
only when another live thread of the scope waits elsewhere, not when it returned), and execute
`Tensor.runMatmul` or `Tensor.runConv` probing every element read and write against the claim. When
`Tensor.layout` is not measured (`tensorops.GRIDS`) or operand types are outside
`tensorops.EXACT_TYPES` / `tensorops.CONV_EXACT`, outputs are written as poison and the thread marks
`chose`, so value-dependent downstream claims stay "cannot check" while exact-extent out-of-bounds
accesses, `tensor-op-scope` and `tensor-op-uniform` still verify. Findings keep source `tensor-op`
and remain preview-gated behind `--preview`. Tests: `tests/test_lean_tensor_replay.py`.

**MPS kernels.** MPS's dispatches run Apple code ([findings.md](findings.md) "Apple code"):
without `--apple-air` their AIR is not disassembled and only stage A's GPU replays look at them;
with it the interpreter and the replay take them like any kernel, but every CONFIRMED or DEFINITE
finding about Apple code is capped at SUSPECT (`pipeline.cap_apple`). A Lean model of MPS's
kernels could therefore make no verdict stronger, and none is planned.

### Races and the other non-fault findings (`Check/Race.lean`)

The replay also decides the stage B finder's races (`race-threadgroup`, `race-device`,
`race-relaxed-flag`, `race-texture`), barrier and `simdgroup_barrier` divergence, misaligned
accesses, uses of an inactive lane's or a never-written value (`inactive-lane-use`, `uninit-use`),
stale-tensor reads, `non-resident`, `infinite-loop`, and Metal 4 tensor-op scope/uniform rules
(`tensor-op-scope`, `tensor-op-uniform`). The certificate carries the
finding's allocation (`address`), `other_thread` and `fact.other_line` (the race's other access)
and `fact.align`.

- **Race.** The partner's threadgroup runs first (as the interpreter ran them), then the
  witness's, under the default schedule with the scheduler's trace on; device memory carries
  over, threadgroup memory is fresh for each. `Race.items` turns the trace and the access log into
  the run's items: every access and every barrier firing, in the scheduler's order. That these
  are exactly the run's accesses is proved (`Check/AccessList.lean`, `items_loop`); a full trace
  makes the run incomplete, so the judge never refutes on it. A race is MSL's data race in the
  model: two accesses touching a common byte, at least one a write, not both atomic, neither
  happening before the other, where happens-before is program order and barrier order,
  transitively closed, in a run with no fence and relaxed atomics only (otherwise "cannot
  check"). Relaxed atomics order nothing (A-RLX; "Relaxed atomics" below). Threadgroups are never
  ordered, so accesses of two threadgroups to device memory race. Narrowed to what the finder
  calls DEFINITE: two threads of one SIMD group are not taken (A-SIMD; the finder says SUSPECT),
  and two plain writes only when each is its thread's last write of the byte and they store
  different bytes (the negation of the premise of `BenignRaces.flush_sound`), so a same-value
  overlap is never confirmed. An unproved search proposes pairs; `racyB` and `wwOK` re-check the
  one confirmed (`Race.judge_confirmed`), and `racy_unordered` gives that neither access happens
  before the other. Refuted only when the claim names its partner in the witness's own
  threadgroup, that threadgroup ran to its end, no thread made a choice, went past a fault or
  diverged at a barrier, the claimed access happens, no access conflicts with it unordered, and
  the run is evidence for every schedule (`everyText`, "No race under any schedule"). A claim
  between two threadgroups is never refuted. A threadgroup that parks on a spin-wait is judged on
  the part of the run before the park.
- **Barrier divergence.** The witness threadgroup runs alone; confirmed when the scheduler fired
  a barrier with threads waiting at two or more sites, one of them the finding's line, in a run
  with no value choice; refuted when it ran to its end with no divergence.
- **Misaligned.** The witness threadgroup runs alone and counts the witness thread's shared
  accesses at the line that declare `align` = `fact.align` (at most 16) and whose offset in the
  `MTLBuffer` (its base taken as 16-byte aligned, as `Machine.check_access` takes it) is not a
  multiple of it; a vector access with naturally aligned elements is not counted. Confirmed when
  one is counted in a run with no value choice; refuted when the threadgroup finished and all such
  accesses there were aligned.
- **Inactive-lane and never-written values.** Two runs of the witness threadgroup give the value
  all zero bits, then all one bits; confirmed when both finish without a choice or a fault gone
  past and leave different device memory: the kernel's output depends on the undefined value.
  Never refuted.
- **Stale tensors** (`stale-tensor-use`). The certificate carries each binding's tensor extent;
  `Cert.extentsDiffer` compares them with the ones Lean reads. `tensorExtents` gives each
  whole-`MTLBuffer` allocation the hull of its bindings' extents, as `machine._storage_extent`.
  `judgeStale` runs the witness threadgroup twice with every slack byte its loads at the line read
  all zero bits, then all one bits (`staleFill`): confirmed when a load at the line read slack and
  the bytes the runs leave inside the tensors' storage differ; refuted when every load at the
  line read only an input tensor's storage; "cannot check" when a run has an unknown value, a
  choice or a fault gone past, parks, or a thread may write slack, or the line reads a buffer
  with no known input extent (`staleWatch`).
- **Unknown values.** The race, barrier and alignment judges accept a run with unknown values
  (`knownValues`): poison stops a thread that uses it as an address or branch condition, so the
  accesses, barriers and addresses the run reaches do not depend on it, and two writes holding
  poison are never a write/write race. They take no run that went past a dropped store. The
  differential judges take no unknown value at all (`valueChoices`): they compare bytes.

Theorems: `Check/Race.lean` `hb_char`, `racy_unordered`, `judge_confirmed`; `Check/Replay.lean`
`judgeRace_confirmed`, `judgeBarrier_confirmed`, `judgeSimdBarrier_confirmed`,
`judgeTexRace_confirmed`, `judgeMisaligned_confirmed`, `judgeTensorScope_confirmed`,
`judgeTensorUniform_confirmed`, `judgeDiff_confirmed`, `judgeStale_confirmed`,
`judgeNonResident_confirmed`, `judgeNonResident_refuted`, `proveCycleLoop_confirmed`,
`proveCycleReplay_confirmed`, `judgeRace_refuted`.

#### No race under any schedule (`Sem/GroupAll.lean`)

The replay runs one schedule, the default order. `exec_raceFree`: if one execution of the model
passes `RaceFree` in every barrier interval (`Phases.Run`), every execution of every interval,
from every interval start of every execution, passes it (`star_istart`: every execution is one of
these). With happens-before program order and barrier order, two accesses of different threads
are unordered exactly when they are in one interval, so no execution has a race.
`loop_raceFree_all` states it for the scheduler: a clean run (every thread returned, no atomic,
fence or spin wake-up, no note) whose table passes `TableExcl`, which the replay checks with
`tableExclB` (`tableExclB_iff`). `everyText` gives the conditions under which the replayed run is
such a clean run of a lawful memory: no synchronisation, no note, no unknown value, no
`MTLBuffer` seen through two views, no byte states stored, and every load answered exactly the
bytes asked for (`initReads`), so the run is the byte memory's (`GroupSpec.byteMem`). Not proved:
that `everyText` checks these conditions of the run, and that turning the trace on changes no
move. The refutation holds for every schedule of the witness threadgroup's threads from the
memory it starts with; other threadgroups writing what it reads is assumption A-REPLAY.

#### Relaxed atomics (`Check/Relaxed.lean`)

A model of MSL's atomics on the run (RC11-style): items with their memory order, reads-from (the
last write before the read: the scheduler's memory is sequentially consistent), modification
order (run order), from-read, synchronises-with (a release, an ordered atomic write or a release
fence before it, read by an acquire, an ordered atomic read or an acquire fence after it) and
happens-before (program order, barrier order, synchronises-with, transitively closed). `hb_fwd`,
`eco_fwd`: both go forward in the run, so the run is coherent (`coherent`) and read-modify-writes
are atomic (`atomicity`). `hb_relaxed`: with no fence and every atomic relaxed, happens-before is
contained in `Race.HB`; `judge_relaxed`: so a pair `Race.judge` confirms is a data race of the
model. Assumption A-RLX. The orders come from the evaluator's requests (`GroupEval.ordOf`: Metal's
order 0 is `monotonic`). Not modelled: fences and ordered atomics, which stay "cannot check", and
a refutation in a run with atomics (they make the run schedule dependent:
`Atomics.rmw_old_values_differ`).

### Tests of the replay

`tests/test_lean_replay.py`:
- planted out-of-bounds reads and writes (device, threadgroup at negative offsets, private
  memory), division by zero, `sdiv` overflow and poison addresses are confirmed, also after other
  threads' faults;
- tampered witnesses (thread, threadgroups, kind, offset, binding, rule, line, fill) and faults
  resting on a fault's result (through a register, device or threadgroup memory) are refuted or
  "cannot check", never confirmed; a division on unknown bytes is refuted under the ones fill;
- function-constant buffers, views of one buffer and inexact inputs are replayed; faults after a
  `freeze` of a fault's result, a fast-math `exp`, threads returned before a barrier, `undef`
  stored to device memory and an atomic out of bounds are confirmed, and those whose address
  rests on such a value never are;
- after a dropped store a fault whose address does not rest on memory is confirmed, one whose
  address is read from memory never is; half `x / c`, `udiv` near 2^32, `madsat`, `popcount` and
  fp32 denormal addresses are never confirmed, an exact `udiv` is;
- the DEFINITE faults of the golden float kernels (`tests/kernels`) are confirmed, and no
  regression fixture's fault finding is refuted;
- planted races in one threadgroup are confirmed; a same-value overlap, a claim at another line or
  allocation, and a partner in the witness's SIMD group are not; a race beside a relaxed atomic
  and data published through a relaxed flag are confirmed, a claim on the atomic is not, a run
  with fences is "cannot check"; the golden kernels' races, barrier divergence, never-written
  read, inactive-lane shuffle and misaligned access are confirmed, and at another line not;
- a planted stale read is confirmed, an in-tensor read refuted; a threadgroup waiting on an
  earlier one's flag is released and its fault confirmed, one waiting on a later one's is
  "cannot check"; a fault after a `simdgroup_matrix` product stored to memory is confirmed, one at
  an address read from the product is not (without tables).

A refutation of a DEFINITE raises `leanexe.Mismatch` under pytest.

## Verdict rules (`Verdict/*.lean`, `VerdictCheck.lean`)

The rules that turn observations into a verdict, without any semantics of the kernel, are Lean's:
- the tier guards, the preview gate and the known-bug labels of `airlean/findings.py`
  (`Verdict/Guards.lean`, with the preview and known-bug tables and one allow-rule per producer of
  `findings.LEAN`);
- stage D's tier (`Verdict/Diffexec.lean`, `Verdict/StageD.lean`: format signatures, caps, the
  exact path, the signature count of the approximate path, the merged-load model);
- stage A's (`Verdict/StageA.lean`: the validation-message parser and the CONFIRMED conditions of
  `gpucheck.validation_findings` and the nondeterminism check; `gpucheck._parse_validation` is
  kept on the Python side only for search and deduplication);
- the float-CAS lint and the CONFIRMED verdicts from GPU observations (below).

`Verdict/Py.lean` gives JSON values Python's meaning (truthiness, `==`, `str`/`repr` in messages,
`fnmatchcase`), because the rules read `details` dictionaries of any values.

`lake exe verdictcheck` reads one JSON request per line and answers each on one line. The
requests are `guard`, `preview`, `hw_gate`, `known`, `mismatch`, `misaligned`, `stage_d`,
`validation`, `nondet`, `observed`, `lint`, `barrier-leads`, `sentinel-leads`, `build-fail`,
`kernel-identity`, `atomics`, `air_facts`, `triage`, `fill`, `live`, `trust`, `verify_seals`,
`patch-accept`, `kernel`, `kernels`, `guard_site`, `devirtualize`, `devirt_check`, `echo`, and
the selection requests below; `tables` returns Lean's tables.
`airlean/verdict.py` sends every batch and its answer is the verdict: there is no Python form of
these rules. A missing or stale executable, a crash, an answer that is not JSON, or a request it
rejects (`{"error": ...}`) is exit 4. Every CONFIRMED or DEFINITE finding that passes carries
`details.verdict = "lean"`. One request decides no verdict: `fixups` (`Verdict/Fixups.lean`) says
how the launch's setup applies each recorded pointer fixup, which stage A's replay and stage D's
GPU run follow (`gpucheck.applied_fixups`); `tests/test_gpucheck_fp.py` compares it with the
interpreter's `machine.applied_fixups`.

**Meaning of the format signature** (`signature_far`, `signature_near`; exact integer arithmetic
on multiples of 2^-133): read in the output's own format the GPU's bits are more than 1/8 of the
expected value away (beyond any rounding difference of normal values), and read in the other
16-bit format they are a nonzero value within 2^-7 relative of it, or within 2^-25 when read as
half. The decision does not prove that the expected value is correct: that rests on the
evaluator's model of the operation.

**Proved and tested.** The verdict rules themselves are proved in `Verdict/Guards.lean`,
`Verdict/Diffexec.lean`, `Verdict/StageA.lean`, `Verdict/StageD.lean`, `Verdict/AirFacts.lean`,
`Verdict/Replays.lean`, `Verdict/BuildFail.lean`, `Verdict/Observed.lean`, `Verdict/FuzzGate.lean`,
`Verdict/Lint.lean`, `Verdict/SentinelLint.lean`, `Verdict/KernelIdentity.lean`,
`Verdict/Select.lean`, `Verdict/Seal.lean`, and `Verdict/Trust.lean` (see the "Verdict rules"
theorem table above); JSON wiring and table parity are checked by tests. Seeded requests (guards, preview decisions, known-bug candidates, the two
full 16-bit pattern sets, stage D, validation and nondeterminism requests, lint modules) and
Lean's answers are expected values in `tests/fixtures/lean_verdict_expected.json.gz`
(`tests/test_lean_verdict.py`; "How the deciders are tested"). The test also checks that Lean's
tables equal the tests' copies (`tests/verdict_tables_ref.py`: known bugs, preview table,
packages, signature caps) and Python's data (the producers of `findings.LEAN`, the constants).
`tests/test_findings.py` asserts Lean's answer on one forged finding per allow-rule. Edge cases
pinned by tests: `tests/test_diffexec.py::test_format_signature_compares_exactly`,
`tests/test_diffexec.py::test_format_signature_ignores_values_near_zero`,
`tests/test_findings.py::test_preview_gate_without_a_tier_to_fall_back_to`.
`AIRLEAN_VERDICT_DUMP=<file>` records the requests of any run.

**Limits.** Python collects the observations (caps, exact bytes, the merged-load runs,
`may_form_pointers`), and they are trusted. Stage D's expected values are Lean's (`leaneval`'s
stage D run, "Stage D's reference run"); Python cuts them into bindings and compares them with the
GPU's bytes. `Verdict/Py.lean` models only what the rules meet (its header lists the
differences); where Lean and Python could print a value differently, the result is the weaker
verdict. `airlean/validate.py` checks the recording format and decides no verdict; the curated
API-validation messages are the `apicheck.VALIDATION` table the `api-validation` guard reads.

## Float-CAS lint (`Verdict/Lint.lean`, `verdictcheck` `lint`)

The lint `float_cas_compare` (`airlean/air/lint.py`) reports DEFINITE a compare-and-swap loop on
`atomic<float>` that decides success with an equality `fcmp` on the returned value: a location
holding a value equal to the expected one but with other bits (+0.0 / -0.0, a subnormal, a NaN
payload) makes the exchange fail while the loop exits, so an update is lost. The AIR itself is
the evidence. `Lint.findings` is the rule over the module the Lean parser reads (`parseModule`): a
call to `air.atomic.*cmpxchg*.f32` returning `float`, an `fcmp oeq|ueq|one|une` on `float` whose
operand is such a result, and a conditional branch on that compare. `findings_sound` proves that
every finding is such a compare, branch and call in one function of the module.

Lean finds the findings; Python words them. `lint.float_cas_compare` sends each module whose text
names a `cmpxchg` to `verdictcheck` (once per module text and process); each finding Lean returns
is DEFINITE with `details.lean` = `verified: verdictcheck lint`. A module the Lean parser rejects
gets no lint finding. A missing or stale `verdictcheck` stops the run (exit 4).
`tests/test_lean_verdict.py` compares Lean's lint with frozen answers, and
`tests/test_air_lint.py::test_lean_finds_what_the_reference_scan_finds` with the reference scan
(frozen in `tests/fixtures/lean_answers/air_lint.json`).

## Barrier-uniformity lint (`Verdict/BarrierLint.lean`, `verdictcheck` `barrier-leads`)

`python -m airlean.air.lint` prints SUSPECT `lint-lead`s: a branch on a thread-dependent value
whose successors reach different threadgroup barriers first. These are leads only, never a
finding of a launch, and no tier rests on them. `BarrierLint.leads` is the rule over the module
the Lean parser reads: thread-dependent values as a least fixed point from the position builtins
through def-use and the phis at joins of thread-dependent branches (joins from `CFG.ipdoms` and
`CFG.region`); the first barrier on every path from each successor, a call into a function with a
barrier counting as one. Python sends the `.ll` text and prints the answer.
`tests/test_air_lint.py` pins it to `tests/fixtures/lean_answers/air_lint.json`. One known
difference: a branch block from which no path returns has no junction in Lean. Nothing is proved
about it.

## Advisory patches (`Verdict/PatchAccept.lean`, `verdictcheck` `patch-accept`)

`airlean/patch.py` searches for a barrier or a bounds guard that makes a stage B finding go away
and runs each candidate again on the Lean finder; `PatchAccept.rule` decides whether one is
shown: the original run still reports the finding, the patched run is complete (stopped for
nothing, every threadgroup the original ran, no new note but adaptive sampling) and reports
neither the finding nor its partner nor anything the original did not. Advice only, no tier.
Tests: `tests/test_patch.py`.

## Identity-sentinel lint (`Verdict/SentinelLint.lean`, `verdictcheck` `sentinel-leads`)

`airlean/air/lint.py` (`sentinel_leads`, `python -m airlean.air.lint --rule sentinel`) emits
SUSPECT `lint-lead`s when a float `max` / `min` reduction (`air.simd_max.*`, `air.quad_max.*`,
`air.fmax.*`, `llvm.maxnum.*`, `llvm.maximum.*` and their `min` counterparts) is seeded with a
large finite constant (`|c| >= 2^13`, negative for `max`, positive for `min`) directly or via a
`phi` / `select` instead of `-inf` / `+inf`. Leads are SUSPECT only; `airlean/fuzz/sentinel_variant.py`
generates inputs strictly beyond the reported sentinel so `fuzzcheck` and `verdictcheck` decide
confirmation (`B-torch201745`).

Proved (`AIRLean.Verdict.SentinelLint.ofFunction_sound`, in `AxiomAudit.lean`): every lead emitted
by `ofFunction` corresponds to a reduction call in the function whose reported `(dir, fkind, bits)`
satisfies `isFiniteSentinelBits` (strictly finite, matching identity sign, `|c| >= 2^13`).

## Custom / JIT kernel identity (`Verdict/KernelIdentity.lean`, `verdictcheck` `kernel-identity`)

`airlean/kernelid.py` checks `airlean:kcall` marks written by `torch.mps.compile_shader` and
`mx.fast.metal_kernel` against the recorded Metal pipeline source of the dispatched kernel.
`KernelIdentity.decide` returns `clean` when the pipeline source contains the call's source (or
when either source is absent), `definite` (`kernel-identity-mismatch`, sealed by `verdictcheck`)
when an eager call with an unambiguous single-dispatch bracket (`[s0, s1)`) dispatches a non-Apple
pipeline whose source does not contain the call's source, and `suspect` when evaluation is lazy
(`mx.fast.metal_kernel`), the mark bracket is ambiguous or covers multiple dispatches, or the
pipeline is Apple code.

Proved (in `AxiomAudit.lean`): `AIRLean.Verdict.KernelIdentity.match_is_clean`,
`AIRLean.Verdict.KernelIdentity.lazy_never_definite`,
`AIRLean.Verdict.KernelIdentity.ambiguous_never_definite`, and
`AIRLean.Verdict.KernelIdentity.definite_sound`.

## CONFIRMED from GPU observations (`Verdict/Observed.lean`, `verdictcheck` `observed`)

Thirteen non-fuzz observation paths (plus `fuzz` via `FuzzGate.lean`, 14 total) make a finding
CONFIRMED from what the GPU did, with no model of the kernel: the
fuzzer's GPU-only library errors (`gpu-error`) and dead workers (`worker-crash`), violated
metamorphic relations (`metamorphic`), the boundary engine's replicated rows (`boundary-rows`),
large-stride probes (`large-stride`), the bench's large-tensor tests (`large-tensor`), the ggml
audit (`ggml`) and ggml exact-design checks (`ggml-exact`), target-harness exact mismatches
(`harness`), call-order mismatches (`call-order`), recorded-op outside-view non-interference
(`non-interference`), contiguous-copy layout replay (`layout-replay`), and exact random-op
invariants (`random-invariant`). The observations (error texts, which run was exact, the harness's comparison
numbers) are trusted; the reasoning from them is a Lean rule per path, a list of named conditions
(the module header lists them; the error classes are `triage.classify_gpu_error`'s lists, the
ggml outcome kinds `classify.classify`'s). Each producer sends the observations of a CONFIRMED
finding (`observed.check`, `observed.decide`); `verdictcheck` answers the conditions that fail.
The finding stays CONFIRMED (`details.lean` = `verified: verdictcheck <path>`) only when none
fails, else it is SUSPECT (`refuted: <conditions> does not hold`). A missing, stale or failing
`verdictcheck` stops the run (exit 4; a fuzz worker exits 4 and the supervisor stops, a bench
case process exits 4 and the bench stops).

`verdictcheck` reads requests as Python's `json.loads` does (`Verdict/JsonLax.lean`): `NaN`,
`Infinity` and `-Infinity` are read as the strings `"nan"`, `"inf"`, `"-inf"`, only where a value
can stand; other text `json.loads` refuses is refused
(`tests/test_lean_observed.py::test_verdictcheck_reads_python_json`). A dead fuzz worker's CPU
replay is judged in Lean from its output (`cpuReplayClean`: exit code 0 and a last JSON line that
reports no error).

Proved: a CONFIRMED answer holds every condition of its path (`confirmed_all`, `failing_nil`); in
particular `gpu_error_confirmed`, `large_stride_confirmed`, `large_tensor_confirmed`,
`ggml_confirmed`, `harness_confirmed`, `call_order_confirmed`, `non_interference_confirmed`,
`layout_replay_confirmed`, `random_invariant_confirmed`, and `ggml_exact_confirmed` (see the
"Verdict rules" theorem table above). The ggml rule reads the locations and the
large-offset flag from the harness records and the case spec itself (`Verdict/Ggml.lean`, as
`classify.abort_location`, `classify.kernel_from_logs` and `cases.is_large_offset_trigger`); a
text with a non-ASCII character gives a location equal only to the same text, and a spec Lean
cannot read counts as large-offset, so its control must be `ok`
(`tests/test_lean_observed.py::test_ggml_locations_and_large_offsets_are_python_s`). Tests:
`tests/test_lean_observed.py` (`verdictcheck`'s answers to seeded random requests over every path
equal frozen answers, `tests/fixtures/lean_observed_expected.json.gz`; each producer's CONFIRMED
evidence passes its rule). Model choices (`str.lower`, `isalnum`, decimal comparison) are in the
module header; each can only make Lean refuse more. Not proved: the observations themselves, and
that the producers send the runs they judged by (the producer tests check this).

## Grid-axis wrap (`Verdict/Guards.lean` `launchRule`)

`pipeline.check_launch` reports DEFINITE `launch-limit` (rule `grid-axis-wrap`, mlx#4717) for a
grid with 2^32 or more threads along an axis. `verdictcheck` `launch` finds the axes
(`Select.gridLossAxes`, `gridLossAxes_pass`) and Python words them: measured on M4, the GPU wraps
that thread count modulo 2^32, so only ceil((N mod 2^32) / T) of the ceil(N / T) threadgroups
run. The finding's details carry the recorded grid, threads per threadgroup and dispatch kind.
The tier guard (`launchRule`) recomputes from them the threadgroups that run and are launched
(`gridLosses`) and passes only when an axis loses threadgroups and the finding reports those two
counts (`launch_pass`; `gridLosses_wrap`: a loss comes from an axis of at least 2^32 threads).
Trusted: the 2^32 wrap (a measurement, `assumptions.GRID_AXIS_WRAP`) and the recording reader
that fills the grid.

## Candidates and selection (`Verdict/Select.lean`, `verdictcheck`)

Which findings exist and which copy of a finding is kept is decided in Lean; Python sends the
findings' keys, tiers and report order and applies the answers:

* `launch`: the grid-loss candidates of a launch (`gridLossAxes`; above).
* `merge`: one finding per key, the strongest (lowest tier rank, then the rest of
  `dispatch.finding_order` the caller sends, then the first), in the order the keys first came
  (`findings.keep_strongest`, `findings.merge_findings`; the stage merges in `analyze.py` and
  `pipeline.summarize`, and the inter-dispatch races of `hazard/races.py`, by tier alone).
  `merge_strongest`: every finding has a kept one of its key at least as strong.
* `merge_new`: stage D's findings merged into the list (`findings.merge_new`,
  `analyze.run_diffexec`): a new finding wins only when it is stronger than every old one of its
  key (`mergeNew_won`) and replaces them.
* `cap`: a CONFIRMED or DEFINITE finding becomes SUSPECT when Python's fact says so: Apple code
  (`pipeline.cap_apple`, `pipeline.apple_origin`) or a recorder that lost events lines
  (`analyze._hazard`, `recording.write_failures`). `capStrong_rank`: a cap never raises a tier.
* `multi_fill`: a DEFINITE of a run that read generated bytes stays DEFINITE only when every
  re-run with another fill saw it DEFINITE (`leanstageb.multi_fill`, `multiFill_definite`); the
  outcome of each re-run (`same`, `not reached: ...`, `suspect`, `absent`) is Lean's too.

Python keeps only work bounds, whose effect is a finding not checked, never a stronger tier: the
threadgroups and time budget of a multi-fill re-run (a re-run they stop before it sees a DEFINITE
leaves it SUSPECT), and the inter-dispatch pair limits of `hazard/races.py` (at most `per_key`
pairs of one shape and `max_pairs` in all, and none of a shape once one is DEFINITE, since Lean
keeps the strongest of a shape). `tests/test_select.py` compares each answer with the reference
`tests/fixtures/lean_answers/select.json` on random inputs.

The rule ids every DEFINITE and CONFIRMED names (`details.rule`) and their basis are Lean's table
`Verdict/RuleIds.lean` (`verdictcheck` `tables`, `rule_ids`; [findings.md](findings.md) "Rule
ids"). `tests/test_finding_rules.py` checks the literal ids of the Lean finder and the Python
producers against it and against findings.md's copy; `Sem/RuleIdsCited.lean` proves the ids the
finder computes (a bad value's use, a race) and stage D's are in it.

## Inter-dispatch ordering (`CmdOrder.lean`)

`CmdOrder.lean` says whether two GPU operations on one buffer are ordered, checking both
directions (is the later-encoded operation ordered before the earlier one, in the order without
value chaining), including Metal 4 stage-/position-/visibility-exact barriers and fences
(`m4BarrierBetween_single`, `m4BarrierBetween_trans`, `m4Direct_ordered`) and texture-scoped
barriers (`texBarrier_scope_ordered`, `texBarrier_bufferScope_insufficient`). Physical-memory
aliasing across distinct `MTLBuffer` objects on a shared `MTLHeap` is decided and proved in
`HeapAlias.lean` (`aliasOverlap_exact_sound`, `aliasOverlap_disjoint_none`, `aliasRaceTier_sound`).
Its `verdict` is "ordered", "-serialized" or "unordered". `lake exe hazardcheck`
decides with the executable form `verdictFast` ("Inter-dispatch rules" below). The definitions
keep the names of the former reference checker `Order`; the dead-write notes of
`airlean/perf.py` (`PerfWrites.lean`) ask `hazardcheck` too.

A false "unordered" is a false positive, so the theorems go in that direction: **every ordering
the program can rely on is found** (`checker_complete`, `ordered_complete`), so a pair whose
verdict is "unordered" is ordered by no chain in either direction, even one through completions
only the recorder saw (`definite_sound`). The converse is false by design: the checker is
generous (fences anywhere in an encoder, `v ≥ w` for events in the forward order, a host-read
event value completes the whole command buffer) and only risks missed races. The orderings Metal
gives (`SpecE`, assumption A-CMD) are listed in the file header.

Hypotheses on the trace: every operation's command buffer is its encoder's, event positions are
distinct, the later operation of the pair was encoded before its command buffer's commit, there
is no spec cycle (a cycle is a GPU deadlock), and `Causal`: a command buffer is seen done only
after every host step that leads to it through the checker's exact edges. `Causal` fails when a
generous edge did not happen (a fence wait whose command buffer finished before the updating one
was committed, an MLX fence kernel of unknown value, a host-read event value that completes
encoders after the signal); the theorems then say nothing.

`verdict` itself is not executed; `hazardcheck` runs `verdictFast` (`CmdOrderFast.lean`). These
orderings are pinned by regression tests, each a case where a pair the program orders must not
be "unordered":
- the later-encoded operation runs first; host synchronisation followed by an event;
  `setSignaledValue:` (`tests/test_hazard.py::test_cmdorder_orderings_are_not_races`);
- tracked buffers order in queue (commit) order, not encoding order
  (`tests/test_hazard.py::test_tracked_buffer_orders_in_queue_order`);
- a completion only the recorder saw, then a commit whose signal releases the other operation's
  command buffer, is at least "-serialized" (SUSPECT)
  (`tests/test_hazard.py::test_completion_then_host_step_is_at_least_serialised`);
- an MLX fence update of a higher or unknown value orders backwards
  (`tests/test_hazard.py::test_fast_synch_wait_released_by_a_higher_update_orders_backwards`).

## Inter-dispatch rules (`CmdOrderFast.lean`, `HazardRules.lean`)

`lake exe hazardcheck` (`lean/HazardCheck.lean`) decides the inter-dispatch tiers.
`airlean/hazard/lean.py` asks it once per process with the trace and the observations each
checker attaches to its candidates (`Finding.obs`): dispatch-race pairs with their witness bytes
(`Verdict.witness`: per direction, the first byte known to differ, its access states and
values), launch limits, failed command buffers' codes, guard traps and unwritten-read
observations. Lean's tier is the finding's tier; the Python checkers compute none. A question
Lean cannot decide (a trace it cannot trust) gives SUSPECT with a coverage note; a missing or
stale executable, a crash or an unreadable answer is exit 4 ("Tool failures"). Before a host
trap's access set is computed, Lean says whether the trace lets it race at all
(`hazard.lean.host_open`).

For a race or host race left SUSPECT, `hazardcheck` also says why, and for each candidate pair
why it is not ordered; Python composes no explanation. `HazardWhy.lean` builds the texts from the
data the decision read: the reason `raceWhy` or `hostWhy` gives is proved true of the trace,
context and observations (`raceWhy_holds`, `hostWhy_holds`) and is given whenever one exists
(`raceWhy_some`, `hostWhy_some`); what a text adds beyond that fact (the M4 measurements) is
documentation. A pair's text (`pairWhy`) is that of its relation (`relation`) and verdict; a pair
Lean did not decide says so and claims no order.

* **Ordering.** `verdictFast` builds the edges of `CmdOrder.GE` from hash tables (fences by
  fence, MLX fence kernels by word, events by event, tracked buffers by one sweep per queue and
  buffer) and searches them. A search result is used only after a check that it is closed under
  the edges and holds the start (`closed_star`); a tracked group whose keys are not strictly
  increasing is an error. `verdictFast_sound`: "unordered" here is "unordered" from `verdict`, so
  `definite_sound` applies. `verdictFast_eq` (`CmdOrderFastComplete.lean`) proves the converse:
  every built edge is one `GE` edge (`edge_ge`, `sweep_sound` for the tracked sweep), `search`
  inserts only reachable nodes (`search_inv`), so a checked search holds exactly the reachable
  set (`fwd_iff`, `bwd_iff`). It needs `KeysUnique` (no command buffer or encoder id listed
  twice), which `hazardcheck` checks (`keysUniqueB`, `keysUnique_of`). Not proved: that no error
  is returned (enough search fuel, `trackedOk`); an error fails closed.
* **Rules.** `raceTier` is DEFINITE when the pair is unordered, some witness byte is an exact
  conflict with a write whose values in the two orders are known and differ, its relation and
  direction are in `measured` (`races.OBSERVED_UNORDERED`), and no case of `unmeasured` applies.
  `race_definite` states this with the M4 measurement as the hypothesis `hM4`
  (`hazards.ordering`, docs/apple-gpu.md section 6), never as an axiom. `threads_definite` and
  `tgmem_definite` take the measured skip and the lost bytes past 64 KiB as hypotheses.
  `gpu_error_confirmed`, `host_definite` and `unwritten_definite` say which observations a
  CONFIRMED or DEFINITE verdict rests on (the host-race trace conditions `DoneBefore`,
  `SeenByHost`, `EventSync` are decided on the trace).
* **The trace.** For a recording, `hazardcheck` reads the process image's trace from the events
  file itself (`Rec/Trace.lean`, "Recording reader and witness certificates"): command buffers,
  encoders, operations, barriers, fences, events, host synchronisation, untracked buffers, blits,
  Metal 4 queues, guard EFAULTs, gaps in the events, indirect-command-buffer dispatches, and per
  encoder and execute call the first and last event of its commands (relation `icb-call`,
  measured). Python sends only the rows that come from the AIR (`may_write`, the MLX fence
  words). A command buffer or encoder id that repeats in the events (an exec recorded before
  format 1.1) leaves every question undecided (SUSPECT).
* **The recorded observations** (`Rec/Observe.lean`). Lean reads from the recording: a
  gpu-error's code and domain (a command buffer with no recorded failure is undecided); a host
  trap, which must match the recording's `host_access` event (else undecided), whether its
  operation is a dispatch with a line, and the byte before it; a race witness byte's previous
  values, from the snapshots at the byte's offset (none for a blit, a key two lines share, or a
  byte without an offset); a launch's threads per threadgroup, dispatch kind and dynamic
  threadgroup memory from its dispatch line and the pipeline's limits from its event
  (`Snapshots.launchRows`). A value Lean cannot read is unknown or the question undecided, which
  only weakens a verdict.
* **The comparisons** (`HazardConflict.lean`, `HazardUnwritten.lean`, `HazardCaps.lean`). Python
  writes each access set's masks, final bytes and snapshot inputs as files (`access.write_side`);
  `access.decide` asks Lean. `conflict` gives the conflict kinds, the tainted bytes, the
  witnesses and the bytes whose final values agree; `conflict_definite` proves that a DEFINITE
  verdict names witnesses, each backing its direction. The scan looks up what the six access
  masks of a byte decide in a table of their 729 combinations; `scan_eq` proves it equal to the
  per-byte scan over `Byte` records. `host_obs` gives a guard trap's observations at the trapped
  byte. `unwritten_gap` gives the bytes of an output a complete run wrote neither plainly nor
  atomically; `unwritten_read` gives the snapshot checks before the reader's run (the producer's
  values, followed through a blit copy, with the bytes to seed) and after it the reader's
  observations (exact bytes bit for bit, floats within a relative 1e-3, not all one value) and
  their tier (`unwrittenTier`). `cap` takes away DEFINITE and CONFIRMED when an access-set run
  read generated bytes, or when the process's events have a gap (except launch-limit and
  gpu-error). `confirm` reads the GPU replays: a race replay that differed from a stable
  serialised result, a sentinel replay that changed nothing while its control changed some.
  `capTier_strong`, `raceConfirm_confirmed` and `launchConfirm_confirmed` state what a strong
  tier rests on.
* **What Python does.** It runs the programs and the GPU replays, reads the dispatch lines and
  snapshots and passes their bytes to Lean, builds the messages from Lean's answers, and picks
  the launch-limit and gpu-error candidates to send (leaving one out only loses a finding). The
  MLX custom-kernel launches and their uninitialised outputs are Lean's (`unwritten_outputs`,
  `HazardBind.outputs`, `outputs_spec`), as is the unwritten-read walk (`unwritten_walk`,
  `HazardWalk.lean`): it finds the readers of an output up to the first committed operation that
  may write it, following a blit copy one step, and checks whether an earlier operation of the
  producer's command buffer may write the output; `walk_sound` proves that no operation before a
  reader stops the walk. Python sends the operations in order with the uids each binds
  (`unwritten.walk_table`); Lean adds each binding's facts from the dispatch lines and the AIR
  (`HazardBind.lean`). The candidate pairs are Lean's too (next section).

**Tests.** Lean's answers on 25 to 40 random traces per rule (plus 400 random launches for
`launch_tier`: every pair's verdict and relation, tiers from random access sets, launches, failed
command buffers, guard traps, host-race trace conditions) and on every recording under
`tests/fixtures` are expected values (`tests/fixtures/lean_answers/hazardcheck.json.gz`,
`tests/test_lean_hazard.py`).
`tests/test_lean_hazard.py::test_caps_and_confirmations` checks the caps on every combination.
The comparisons and the walk are compared with reference implementations on random access sets,
producers, readers and snapshots (`tests/hazard_ref.py`; `tests/test_hazard_conflict.py`,
`tests/test_hazard_unwritten.py`, `tests/test_hazard_host.py`,
`tests/test_hazard_unwritten.py::test_lean_unwritten_walk_is_the_pythons`).

## Candidate pairs enumerated in Lean (`CmdOrderExact.lean`, `HazardPairs.lean`)

`hazardcheck` also enumerates the dispatch-race candidate pairs, so no pair that a wrong
"ordered" would hide goes unasked. Per binding it reads the AIR facts as a code
(`HazardBind.raceMode`: may access, may write, only reads) and the MLX fence kernels
(`HazardBind.fenceOf`) from the dispatch lines and each kernel's AIR. Lean answers every pair of
`Cand` (both operations in committed command buffers, both may access the buffer, one may write
it and not both only read it, not two fence kernels on their fence word) that nothing orders,
with `verdictFast`'s verdict and the pair's relation (`HazardRules.relation`).

* **Complete.** `pairs_complete`: every `Cand` pair whose `CmdOrder.verdict` is not "ordered" is
  in the answer, or the answer says it was cut at its cap (`lean.PAIR_CAP`, 100,000 pairs).
  Pairs are skipped only by `quick` (`quick_ordered`: a barrier, a tracked buffer, a path of `GE`
  edges found in precomputed tables, a completion the program saw before the commit) or by
  `verdictFast` answering "ordered" (`verdictFast_ordered`: every edge it builds is a `GE` edge
  once the trace has distinct ids, checked by `wfB`). A trace with a repeated id or operation
  number gets no pairs, only a note.
* **Budget.** Past a budget of full verdicts (four graph searches each; `lean.PAIR_BUDGET`, 500
  to 20,000 by trace size) a pair is answered "not decided" and reported with a coverage note.
  The race question still evaluates it.
* **Host race.** A guard trap on an MLX fence word is the fence itself: `hostTierW` drops it
  (`hostTierW_fence`); every other one keeps `hostTier` (`hostTierW_other`).
* **AIR facts** (`hazardcheck` `air`, `HazardAir.lean`, `HazardAirFile.lean`). Each buffer
  binding's read-only, declared, unused (also behind a false `[[function_constant]]`) and
  declared read-only status and element type; whether the kernel forms pointers from data
  (`formsPointers`), may synchronise with the CPU (`hostSync`, host race) and which threadgroup
  arguments it declares (launch limit). Python finds the kernel's AIR file (`bindings.air_facts`,
  `bindings.air_path`); `hazardcheck` parses what the kernel uses of it with
  `Kernel.parseKernel`. These facts only drop pairs or keep a verdict from DEFINITE, so no
  theorem rests on them; `tests/test_hazard_air.py` compares them with a reference
  (`tests/fixtures/lean_answers/hazard_air.json`) on the committed leandiff and regression kernels.

**Tests.** The pair sets (frozen at the time they matched brute-force enumeration on random
traces) are checked against expected values (`tests/test_lean_hazard.py::test_pairs`; cap and
budget: `test_pairs_cap_and_budget`).

## Metal API rules (`ApiRules.lean`, `ApiRulesCheck.lean`)

`lake exe apicheck` (`lean/ApiCheck.lean`, one table per input line) computes the rows from a
table of a process image's API events (command buffers, releases, "concurrent" events,
validation messages, residency queries); Python writes the findings from them. For a recording,
Lean reads the table itself (`Rec/Api.lean`): command buffers, releases and "concurrent" events
from the events file; validation messages, the census and the late residency from the meta file.
Python sends only two facts from the AIR: the dispatches whose kernel cannot hand data to the CPU
(`quiet`; any other dispatch makes its command buffer signalling) and the dispatches that use a
buffer (`uses`; with blits of a non-empty range, read by Lean, they make `Pending.access`). Both
only weaken a verdict when a row is missing. A command buffer id that repeats in the events (an
exec recorded before format 1.1) leaves every use-after-free SUSPECT. `apicheck.table` builds the
same table for traces made in memory.

**use-after-free.** The recorder writes a release event when a buffer is freed or made purgeable
while command buffers that use it (bound, blitted, `useResource`) have not completed, with each
one's status read then. `UseAfterFree` is the bug: the buffer was freed (A-RETAIN: a purgeable
state may wait for the GPU and a retained command buffer keeps the buffer, so neither can be
DEFINITE); the command buffer `C` has unretained references and runs; its work reads or writes
the buffer (`Pending.access`, A-ACCESS); and for every set of things the program may have learnt
by the free (`Obs`: an event value, a completion, admissible under A-REPORT) and every real queue
assignment agreeing with the recorded queues, if the run it saw is possible, so is one that runs
`C`'s work after the free. Executions (`Consistent`) give each command buffer one instant for its
GPU work, after its commit, before every completion seen and every status read that says done, in
queue order (Metal may overlap them; more constraints only make the existence claim stronger),
with every event wait and observed event value released by a signal or a host
`setSignaledValue:`.

`definite_sound`: DEFINITE (`uafTier`) implies `UseAfterFree`. Either `C` was committed after the
free, or no command buffer that is `C` or may be queued behind it was seen done at or before the
free and none committed before it signals (A-OBS: the table marks as signalling every command
buffer with an event signal, an MLX fence update kernel or a kernel that may hand data to the CPU
through memory); then delaying `C` and everything queued behind it past the free keeps every
constraint. The exclusion theorems (`excluded_status`, `excluded_seen`, `excluded_signal`,
`excluded_access`) show each excluded case can leave no such execution. The rule stays coarse
where that is safe: any signal counts, whatever its event, value or place in the command buffer.

A "use" in a release event is the recorder's: every buffer bound on an encoder of `C`, blitted or
given to `useResource`. Metal keeps encoder state, so a buffer stays bound at indices the next
kernel does not declare (a stale binding). `apicheck.table` sets `Pending.access` only for a blit
of `C` that copies from or to the buffer, or a dispatch of `C` that binds it at an argument its
kernel's AIR declares and uses (`hazard.bindings._binding_modes`); otherwise the finding is
SUSPECT (`excluded_access`). Nothing links A-ACCESS itself to the code: an argument the AIR uses
may still go untouched on the recorded inputs.

Regression cases, each a DEFINITE where the program may have known the command buffer had
finished, now SUSPECT (`tests/test_apicheck.py::test_use_after_free_what_the_program_may_know`,
`tests/test_apicheck.py::test_use_after_free_kernel_may_hand_data_to_the_cpu`): a command buffer
enqueued behind `C` but committed first and seen done; an event signal in a command buffer queued
behind `C`; a status read at another release saying a command buffer queued behind `C` was done;
`C` itself seen done before the free; a kernel in `C` (or behind it) that may hand data to the
CPU, such as MLX's fence update. `C` committed after the free is DEFINITE whatever it signals.

**api-concurrent-use.** `LStep` models the recorder's `enc_busy_in`: a thread enters an encoder
method only from outside one (`outer`), takes the lock or writes a "concurrent" event and waits.
`concurrent_sound`: the event is written only while another thread holds the lock, so two
different threads are inside at once. The rule (`concurrentTier`) also asks for two known,
different thread ids, since the other thread's id is read without the lock.

**non-resident.** `residency_complete`: when `resWhy` says complete (a complete census that names
no call with a residency word, nothing made resident on the encoder after the launch), every
resource made resident for the launch (any call on the encoder, any residency set) was made so by
a hooked call the recorder counted; so a resource it did not count was not resident.

**api-validation.** `kindOf` and `ApiRulesCheck.validationRows` keep the curated messages
(`apicheck.VALIDATION`), one per kind and text with addresses reduced to `0x`.

**Tests.** Lean's rows on 60 random tables (queues 1, 2 and unknown, retained or not, commits and
enqueues in any order, signals, host waits, completions, releases with every status, concurrent
events, residency queries, validation messages) are expected values (`tests/test_lean_api.py`,
`tests/fixtures/lean_answers/apicheck.json.gz`). Lean's reader of the table is compared with
`apicheck.table` and `recording.meta_images` (`tests/test_lean_rec_read.py`); the AIR facts of
A-OBS and A-ACCESS are Python's and only tested.

## Error bounds (`ErrorBounds.lean`, `FormatBounds.lean`, `KernelBounds.lean`)

The fuzzer flags a float result when its error is at least `MARGIN = 10` times a bound from an
error model (`airlean/fuzz/tolerance.py`); a model that is too small is a false-positive risk.

**Model.** Numbers are `Rat`. A rounded addition of computed `a`, `b` adds `δ` with
`|δ| ≤ u |a + b|`, `|δ| ≤ |a|` and `|δ| ≤ |b|` (round to nearest: `a` and `b` are floats at
distance `|b|` and `|a|`); an fma step has only `|δ| ≤ |x y|` on its exact product side. `Ev` is
any summation tree of such steps (sequential, pairwise, SIMD trees, split-K, fma chains); leaves
may carry a relative error `w` (rounded products).

**`ErrorBounds.lean`.**
* `tree_bound`, `sum_bound`: `|v - s| ≤ (n - 1) u Σ|x|` for every tree and every `n` (the
  Jeannerod-Rump bound; no `n u < 1` condition). `dot_bound`: `(n u + (n - 1) u²) Σ|a b|`.
* `sum_python`: with the accumulator equal to the output type, or at least one bit wider and
  rounded once at the end, the result is within `ops_reduce.sum_bound`'s `(n + 2) u Σ|x|`.
* `mean_bound`, `dot_python` (`ops_linalg.mm_bound`'s `(K + 2) u Σ|a b|`, needs `(K - 1) u ≤ 1`).
* `var_bound` (two-pass; `sq_dev_shift`: `Σ (x - m̂)² = Σ (x - m)² + n (m - m̂)²`) and
  `std_of_var` (the two forms of the std bound, `min(B / sd, sqrt(B))`).
* `softmax_bound`: the normalisation `ŷ = fl(ê_i / Ŝ)` given the exponentials' errors.

**`FormatBounds.lean`** (inputs are already floats of the format; the output rounding to float16
or bfloat16 is `round_out`, also after a float32 rounding, i.e. double rounding):
* `ev_mag`, `add_operand_mag`, `fma_operand_mag`: every computed value, and the exact operand sum
  of every rounded addition or fma, is at most `(1 + (n - 1) u)(1 + w) Σ|x|`. Rounding a value of
  magnitude at most the largest finite `M` stays finite, so nothing overflows below that
  threshold. `opbase.sum_overflows` marks exactly the rows above it as loose (sum, mean, cumsum
  per prefix, matmul with `w = u`, the 1- and 2-norm with `w = (1 + u)³ - 1` for squares).
* `inf_accept`: an overflow of the final rounding needs no mask. If `|v - s| ≤ B < M < |v|` then
  `M < |s| + B` and `s` has the sign of `v`: the comparator's rule for accepting `±inf`
  (`tolerance._ratios`). On non-loose rows the sum and dot bounds are below `M`.
* `dot_any`: `((K + 2) u + (K - 1) u²) Σ|a b|` for every `K` (`bounds_gen.dot_coef`, used by
  `ops_linalg.mm_bound` and `ops_linalg.conv_bound` with one more term for the bias).
* `sqrt_rel`, `norm2_bound`, `rel_step`: if `|a² - b²| ≤ c b²` then `|a - b| ≤ c b`, and
  `|a - b| (2 - c) ≤ c b` for `c ≤ 1`. `ops_reduce.norm_bound` (2-norm): squares `(x / scale)²`
  with relative error `w = (1 + u)³ - 1`, `c = (n - 1) u (1 + w) + w`, then the square root
  (4 ulp, taken as `8 u`), the rescaling multiply and the output rounding. The 1-norm is
  `sum_python`; the max-norm is exact.
* `tree_abs`, `affine_chunk`: affine quantized matmul `Σ_k x_k (s q_k + b)`. MLX computes
  `s Σ x q + b Σ x` per chunk of a group (`qdot` in its `quantized.h`); dequantize-then-multiply
  is chunk length 1. A chunk is within `(g (1 + u) + u) A'`, `g = (m u + (m - 1) u²)(1 + u) + u`,
  `A' = Σ |x| (|s| q + |b|)`, and a tree over at most `K - m + 1` chunks adds `(K - m) u (A' + E)`.
  `ops_misc.qmm_bound` takes the largest over `m` up to the group size and computes `A'` from the
  packed weights (`ops_misc.unpack_q`).

**`KernelBounds.lean`** (the kernels' own steps):
* `Rs`, `rs_sound`, `rescaled_bound`: softmax and logsumexp as MLX computes them (looped kernels
  above 4096 terms: a running maximum per thread, the partial sum times `exp(m_old - m_new)`
  whenever it grows, then the same per SIMD group and per threadgroup; the composite path for
  other axes is the case without rescalings). In the frame of the final maximum a rescaling
  multiplies a subtree by `c`, `|c - 1| ≤ r` (`ev_scale`), a leaf is a computed exponential within
  `g - e` of `e`; then `|Ŝ - S| ≤ (n - 1) u G + (G - S)`, `G` each leaf's `g` times `1 + r` of
  every rescaling above it. `rescaled_range`, `add_ge`: `Ŝ ≤ (1 + (n - 1) u) G`, and `Ŝ ≥ 1`
  since the maximum's term and its rescalings are `exp(0) = 1` exactly (measured) and adding a
  nonnegative term never decreases the sum.
* `softmax_rescaled`: `ŷ = ê' / Ŝ` within `(α + β) y / (1 - β)`; `opbase.rescaled_sum` computes
  `β`, `ops_nn.softmax_bound` the bound. `ops_reduce.lse_bound`: `|log Ŝ - log S| ≤ β / (1 - β)`
  (`|log(1 + z)| ≤ |z| / (1 - |z|)`, outside Lean), the log's 4 ulp, `+ m` and the output rounding;
  `ops_nn.log_softmax_bound` adds two more roundings.
* `rsqrt_rel`, `mul_err`: `|q̂ - q| ≤ g q` gives `1 / sqrt q̂` within `g / (2 - 2g)`.
  `ops_nn.rms_bound`: the sum of squares is an `Rs` tree without rescalings. `ops_nn.ln_bound`
  (two passes): `mean_bound`, `d̂ = x - m̂`, `var_bound`, `+ eps` and `d̂ r̂` (`mul_err`), then the
  cast, `w z` and `+ b`. MLX's kernels accumulate in float32 for every input type
  (`ops_nn._norm_u`).
* `addmm_bound`: `alpha (A B) + beta C` from a dot product within `E` (`dot_any`), each side with
  relative `k = (1 + u)³ - 1`, then the sum and the output rounding (`ops_linalg.addmm_bound`).
* `ops_mlx_extra`: block-masked matmul's masked products carry `w = (1 + u)³ - 1`, the output mask
  and the output rounding are two `round_out`s (`bounds_gen.masked_coef`); segmented and gather
  matmul are `dot_any` per output (`bounds_gen.dot_bound`); fp-quantized matmul is
  `affine_chunk` with `b = 0` (`ops_misc.qmm_coef_max`).

**Assumptions (not in Lean).** A computed exponential `exp(-t)`, `t ≥ 0`, is within a factor
`(1 + 8u)(1 + u) exp(5 u t)` (`opbase.exp_factor`; Metal specifies `fast::exp` to `3 + 2|t|` ulp
and the precise one to 4; its argument `x - m` is rounded, `|Δt| ≤ u t`); `exp(0) = 1` exactly;
results below the smallest normal are within `flush_slack`. These were measured on the GPU to
hold with room to spare. A leaf collects `R + 1` such factors, `R = ceil(n / 128) + 1`
rescalings above 4096 terms (`opbase.rescales`), `R = 0` otherwise. Torch's MPSGraph softmax is
assumed to be one of these algorithms (its source is not available). `log` and `rsqrt` are 4 ulp
(`8 u`); MLX compiles its kernels with `-fno-fast-math` (precise `log`).

**Flush to zero.** float32 and bfloat16 kernels may flush subnormal results (`flush_slack`).
Inside a positive sum of exponentials or squares this is in the bound: a term below the smallest
normal (or a subtree whose rescaling factor is) is a leaf off by `flush_slack`. Inside a signed
sum a flushed partial sum is not bounded by the model. If every nonzero term is at least
`2^-102` (so a multiple of `2^-125`), every exact and rounded partial sum is a multiple of
`2^-125`, so a nonzero one is normal; factors of at least `2^-40` give products (and fma
partials) that are multiples of `2^-126`. Rows with a nonzero `|x| < 2^-102` (sum, mean, cumsum,
layer norm, scatter-add positions; `opbase.FLUSH_SUM`) and matmul rows or columns with a nonzero
factor `|v| < 2^-40` (`opbase.FLUSH_DOT`) are loose (`opbase.tiny_terms`). This argument is not
mechanised. float16 kernels keep subnormals.

**Tests.** `tests/test_lean.py::test_*_covers_lean` evaluate the Python bound functions on inputs
whose proved worst case is exact, for every length and dtype the generators use, in both
accumulator cases: sum, mean, cumsum, matmul and conv, the 1- and 2-norm and quantized matmul are
covered without the margin; variance is covered (`ops_reduce.var_bound` is the larger of the
proved two-pass bound and an unproved bound for updating algorithms). Also
`tests/test_lean.py::test_overflow_masks_follow_lean`, `test_softmax_lse_bounds_cover_lean`,
`test_norm_kernel_bounds_cover_lean` and `test_addmm_and_masked_bounds_cover_lean`.

**Not covered.** The exponential, log and rsqrt error models (measured assumptions; `Rat` has no
`exp`); Welford variance; conv by Winograd-style algorithms (torch's tile term and the 4 ulp conv
keeps); products and the elementwise ulp models.

## Generated fuzz bounds (`Bounds/Fuzz.lean`, `Bounds/FuzzSound.lean`)

The fuzzer's tolerances and overflow masks for the ops above have one source: the `Rat`
definitions of `Bounds/Fuzz.lean`. `lake exe boundsgen` (`lean/BoundsGen.lean`) reads each
definition's elaborated term (`+ - * /`, numerals, `let`, `if` on `≤` / `<`, calls to earlier
definitions) and prints `airlean/fuzz/bounds_gen.py`, which is committed; the fuzz modules call
it instead of spelling the formulas out. `Bounds/FuzzSound.lean` proves each definition is the
bound of the corresponding theorem of `ErrorBounds.lean`, `FormatBounds.lean` or
`KernelBounds.lean`, for every value of the flush terms (`tau`, `phi`, `f`) at least 0.

**The float64 evaluation.** Each generated `_f` maps float64 intervals to an interval holding the
exact rational value of the definition at every point of its arguments: every operation rounds
outward (`np.nextafter`), a division by an interval holding 0 gives `(-inf, inf)`, `0 · inf` is
0, NaN stays NaN (no bound), and an `if` the intervals do not decide gives the hull of both
branches. The public `f` returns the upper end, so the bound used at run time is at least the
proved `Rat` value at the float64 inputs. Two tests link them:
`tests/test_lean.py::test_bounds_gen_is_generated` (the file is what `boundsgen` prints) and
`tests/test_lean.py::test_bounds_gen_encloses_lean` (for every generated function, at 40 points
drawn randomly from a fixed pool including zero counts, the formats' `u`, and values on both sides
of typical conditions, the interval holds the exact value `lake exe boundsgen eval` computes).

Outside that guarantee: the inputs (`Σ|x|`, `Σ (x - m)²`, `G`, `S`, `1 / sigma`, the references)
are computed by NumPy in float64, with relative error about `n 2^-53`, far inside `MARGIN = 10`;
`exp`, `log`, `sqrt` and the measured models of the previous section stay in Python. The Python
around a generated call only takes maxima of generated bounds or adds nonnegative terms (ulp
allowances, conv's tile term), so it stays above the proved value.

**Inventory.** Every bound and mask of `airlean/fuzz` and its Lean status.

| Python | Definition (`bounds_gen`) | Status |
|---|---|---|
| `ops_reduce.sum_bound` (sum, mean), `cumsum_bound` per prefix | `sum_bound`, `mean_bound` | `sumBound_sound`, `meanBound_sound` |
| `ops_index.scatter_add_check` (scatter_add, index_add, at_add) | `sum_bound`, + 2 ulp | `sumBound_sound`; the 2 ulp are slack |
| `opbase.sum_overflows` (sum, mean, cumsum, matmul, norms, scatter-add) | `ovf_bound` | `ovfBound_sound`, `ovfBound_fma_sound` |
| `ops_linalg.mm_bound`, `conv_bound`; `ops_mlx_extra.seg_bound`, `gmm_bound`, `convt_bound` | `dot_bound` | `dotBound_sound`; conv's 4 ulp and tile term are not proved |
| `ops_mlx_extra.bmm_bound` | `masked_bound` | `maskedBound_sound` |
| `ops_misc.qmm_bound`, `ops_mlx_extra.fpqmm_bound` | `qmm_coef` (the largest over chunk lengths `m`), `scaled` | `qmmBound_sound` per `m` |
| `ops_linalg.addmm_bound` | `addmm_bound` | `addmmBound_sound` |
| `ops_linalg.mm_loose` for addmm | `addmm_ovf` | not proved (`ovfBound` with rounded products and the epilogue's four roundings) |
| `ops_reduce.norm_bound` (ord 1, 2) | `sum_bound`, `norm2_bound` | `sumBound_sound`, `norm2Rel_sound`; `2 sqrt(n min_normal)` for flushed squares is not proved |
| `ops_reduce.var_bound` (var, std) | max of `var_bound`, `var_updating` | `varBound_sound` (accumulator = output type; a wider one is checked numerically by `test_var_bound_covers_lean`); `var_updating` (updating algorithms) not proved |
| `ops_reduce.var_loose`, `ops_nn.norm_loose` (layer norm) | `var_ovf`, `ovf_bound` | `varOvf_sound`, `ovfBound_sound` |
| `ops_nn.softmax_bound`, `opbase.rescaled_sum` | `softmax_bound`, `rescaled_beta`, `rescaled_max` | `softmaxBound_sound`, `softmax_crude`, `rescaled_sound`; the exponential model is an assumption |
| `ops_reduce._lse_sum_overflows` | `rescaled_max` | `rescaled_sound` (`Ŝ ≤ rescaled_max`) |
| `ops_reduce.lse_bound`, `ops_nn.log_softmax_bound` | `lse_bound`, `log_softmax_bound` | compositions without an end-to-end theorem (no `log` in `Rat`); `test_softmax_lse_bounds_cover_lean` |
| `ops_nn.rms_bound`, `ln_bound` | `rms_g`, `rms_bound`, `ln_g`, `ln_bound` | built from `rsqrtRel_sound`, `rel_step`, `mul_err`, `meanErr_sound`; no end-to-end theorem; `test_norm_kernel_bounds_cover_lean` |
| `ops_torch_extra.norm_check` (batch statistics), `_pert_bound`, `complex_check`, `_igamma_extra`; `ops_mlx_grad.fft_vjp_bound`; `ops_nn.sdpa_check`; `ops_mlx_extra2.cu_bound` | `norm_rel`, `norm_bound`, `pert_bound`, `complex_extra`, `igamma_extra`, `fft_bound`, `sdpa_ds`, `sdpa_bound`, `cu_bound` | not proved (measured or heuristic formulas); single-sourced for the fuzzer and `Fuzz/More.lean` |
| `opbase.tiny_terms`, `FLUSH_SUM`, `FLUSH_DOT` | none | the multiple-of-`2^-125` argument under "Flush to zero", not mechanised |
| `tolerance.flush_slack`, `opbase.exp_factor`, `opbase.rescales`, the `log` / `rsqrt` 4 ulp | none | measured assumptions (previous section) |
| `ops_elem` (`unary_bound`, `pow_bound`, `fmod_bound`, `floordiv_bound`), `opbase.ulp_bound` (also `ops_inplace` `index_add_`) | none | per-element ulp models, not proved |
| `ops_reduce.prod_bound`, `cumprod_bound`, `lcse_bound`, their masks; `ops_linalg.conv_loose` | none | not proved |
| `ops_misc.quant_bound`; `ops_mlx_extra` `fprt_bound`, `had_bound`, `xent_bound`, `cplx_bound`, `comp_bound` | none | not proved |
| attention and rope: `rope_bound`; `ops_mlx_extra2` `sdpa_ext_bound`, `sdpa_vjp_bound`; `ops_torch_extra._attn_bound` | none | not proved (the score dot products use `dot_python`'s `(K + 2) u`) |
| `ops_mlx_grad` (`scan_bound`, `norm_vjp_bound`, `rope_vjp_bound`, `vmap_bound`), `ops_torch_extra` (`_interp_bound`, `_cpu_formula_bound`, the loss / linalg checks, `norm_check` with running statistics), `ops_cov_mlx` | none | not proved |

Scatter-add positions with a nonzero term below `FLUSH_SUM` are loose: in float32 and bfloat16,
more than ten flushed partial sums at one position exceed `MARGIN` times `flush_slack`
(`tests/test_fuzz_fp.py::test_scatter_add_with_tiny_terms_may_flush`).

## Fuzz CONFIRMED decided by Lean (`Fuzz/*.lean`, `FuzzCheck.lean`)

A fuzz finding whose GPU and CPU observations pass the gate's other conditions (below) goes to
`lake exe fuzzcheck` (`airlean/fuzz/triage.py`). `airlean/fuzz/leanfuzz.py` sends, for up to six
failing output elements (the worst one and the samples), one line each: the op (`lib.name`), the
input values that element depends on (binary64 bit patterns: exact), the GPU value, the CPU
backend's value of the same element (`cpu`) and the fuzzer's float64 reference. Lean recomputes
the exact value (`Rat`; intervals for exp, log, sqrt, logsumexp, softmax, log_softmax) and the
op's bound (`Fuzz/Bounds.lean` plus the allowances below), and answers `confirmed`, `within` or
`unchecked`, with the same check's verdict on the CPU's value (`cpu=`). Python names the op,
never the bound. `details.lean` holds the text: `refuted: ...` when Lean puts the GPU value within
the bound (logged as a tool bug), `unchecked: <reason>` otherwise and when every element Lean
confirms has a CPU value outside the bound too. A missing or stale `fuzzcheck`, a crash, a
timeout or an unreadable answer is exit 4, never a SUSPECT.

**The fuzz gate** (`Verdict/FuzzGate.lean`, `verdictcheck` `observed` path `fuzz`). Python runs
the GPU and the CPU and sends what they did (the mismatch kind, the GPU reproductions, the CPU
backend's result and, for float16 and bfloat16, its float32 path's, the half-precision
accumulation measurement, the fresh-process repro, the `fuzzcheck` verdict pairs). The finding is
CONFIRMED exactly when every condition of `FuzzGate.rule` holds: a hard kind or a documented tie,
3/3 reproductions, the CPU passes (or half-precision arbitration), the fresh-process repro, and an
element `confirmed` on the GPU and `within` on the CPU (`rule_confirmed`). If Lean's model puts
the CPU's value out of the bound too, the model or the reference may be wrong, so the finding is
SUSPECT. Python asks the gate first without the last two conditions, to decide whether to
minimise and run the fresh process; this can only skip work for a finding the gate would refuse.
Python's comparators and float64 references (`airlean/fuzz/tolerance.py`, the op modules) choose
the candidates and the elements; they decide no tier.

**Modelled ops.** matmul, addmm, gather_mm, segmented_mm, block_masked_mm, conv1d/conv2d (torch
conv2d with the Winograd tile term), PyTorch's conv1d weight and bias gradients (`grad_conv1d`
outputs dw and db as dot products of `g` with the input, or with ones, under the conv1d bound),
affine and fp quantized matmul (incl. gather), weight_int8pack_mm, sum, mean, cumsum, integer ops
(sum, cumsum, add, sub, mul, floor_divide, remainder, maximum, abs, negative, shifts, bitwise
and/xor; wrapped to the output dtype), max/min, cummax/cummin, max_pool1d-3d values,
argmax/argmin (any index of the extreme value; for `torch.argmax` and `torch.argmin`, which
document the first one, the first index when the fuzzer's reference is it and the extreme is not
zero, whose sign the check does not keep), sort/argsort values and indices (stable: the stable
order; -0 == +0), any/all (exact: some / every value nonzero; for a flushing format a subnormal
may read as zero), elementwise add, subtract, multiply, divide, square, reciprocal, sqrt, rsqrt,
exp, log, maximum, minimum, abs, negative, remainder, and logsumexp, softmax, log_softmax (the
`opbase.rescaled_sum` bounds, rows up to `Check.maxRow` values), and the ops of `Fuzz/More.lean`,
`Fuzz/OpsExt.lean` (`var`/`std`, `prod`, etc.), `Fuzz/SpecialVal.lean` (special-value NaN/Inf
conventions), and `Fuzz/ValueMove.lean` (value-movement invariants).

**Fail closed (`unchecked`).** Ops or outputs without a model (PyTorch's layer and RMS norms, batch
and instance norms, scans other than cumsum, FFT other than irfft, linear algebra,
attention other than `sdpa`, crashes), NaN inputs except as below, infinite inputs except PyTorch's
`remainder` divisor (below), a possible overflow, subnormal inputs of max/min on a flushing format,
elements with more than `leanfuzz.MAX_VALUES` (2^18) input values, and any element whose float64
reference is farther than `B / 16` from Lean's exact value (`Check.refOk`: the Python extraction of
the inputs is untrusted; this catches an extraction that disagrees with the fuzzer's reference).

**Proved and not proved.** Proved: the dot, sum, mean and addmm bounds are the theorems'
expressions (`Fuzz/Bounds.lean`); the underflow allowance `Check.flushB` of the dot (`mm`), sum
and mean bounds (`Fuzz/Flush.lean`: `dotU_sound`, `sumU_sound`, `meanU_sound`); the exponential
and square-root enclosures; the judge (`judge_num_sound`). Not proved, added by the check: the
per-output flush slack (`tolerance.flush_slack`), library-function ulps (`Check.elemUlps`), the
Winograd tile term, the underflow of addmm's epilogue (`8 (1 + u)^4 mn`) and of masked and
quantized products; `maskedB` and `qmmB` are the Python formulas (`bounds_gen.qmm_coef`,
`bounds_gen.masked_coef`) with no new theorem; the rescaled-sum bounds are the formulas of
`opbase.rescaled_sum` evaluated with enclosures. Analysis facts taken as given (Lean core has no
reals): the limit of the exponential series, `exp` positive and increasing, `exp (2y) = (exp y)²`
and `exp y ≤ 1 + y + y²` on `[0, 1]`. Tests: `tests/test_lean_fuzz.py` (the known fuzz bugs of
`tests/fixtures/lean_fuzz/known.txt`, `known_public_large.txt.gz` and the bug folders'
`lean_fuzz.txt` / `lean_fuzz.txt.gz` confirmed; B-torch193577 from its bench case generated
GPU-free with the batches past 2^16 left out, and pytorch#200266's NaN for an infinite divisor;
near misses within the bound not; outputs the fuzzer accepts never confirmed).

**The ops with no rounding model** (`Fuzz/More.lean`, `Fuzz/Series.lean`, `Fuzz/Special.lean`).
`More.checkAll` decides these and falls back to `Check.check`; each element is checked for every
accepted input variant (as given; flushed for float32 and bfloat16 subnormals). The bounds are the
fuzzer's (the definitions of `Bounds/Fuzz.lean`, evaluated at the exact values), widened where
the fuzzer rounds an input of the bound (`2^-30` relative for float64 weights and deviations,
`2^-20` for float32 norms).

| op | exact value | bound or rule |
|---|---|---|
| `scatter_reduce` (amax, amin, prod), `m_scatter_set` | the element and the updates whose index (negative: from the end) is its position | exact; a product not a power of two, or different values written to one element: unchecked |
| `grad_hardtanh`, `grad_relu6` | `g` strictly inside `(min, max)`, else 0 | exact |
| `grad_max_pool1d`-`3d` (indices) | the flat position of the window's maximum | exact; a maximum that is not unique: unchecked |
| `remainder` | `x - y ⌊x / y⌋` | `fmod_bound`: 2 ulp of `y` and 2 of the result |
| `torch.remainder`, finite `x`, infinite `y` | "Python's modulus operation" (the torch documentation): `x` when `x` is zero or has the sign of `y`, else `y` (`-1.0 % inf == inf`) | exact (pytorch#200266: NaN on the GPU) |
| `sdpa`, fully masked row | none | NaN, 0, `mean(v)` (relative `10^-2`) or the unmasked row (relative `2·10^-2`) |
| `sdpa` | softmax weights (`expFast` enclosures) times the value column | `sdpaBound`, `ε` from `sdpaDs` |
| `group_norm` | `(x - μ) / sqrt(var + eps) · w + b` (sqrt enclosure) | `normRel`, `normBound` |
| `irfft` (`irfft_cdc`) | `numpy.fft.irfft` of the row, angles `π t` with `π ∈ piIv` | `fftBound + 10^-30` |
| complex `sqrt` (MLX, real or imaginary part) | the cancellation-free principal root; for `a < 0`, `b = 0` either sign | `cuBound` with `F = sqrt\|z\|`, `D = F / 2` |
| complex `sinh` (PyTorch) | `sinh a cos b + i cosh a sin b` (`Series` enclosures) | `pertBound + complexExtra`, `dev ≤ 2^-18 \|z\| cosh(\|a\|(1 + 2^-18))`; judged on the distance in the complex plane |
| `gammainc` | `x^a e^-x / Γ(a+1) · Σ_k x^k / ((a+1)···(a+k))` | `pertBound + igammaExtra`; `dev` from `P` increasing in `x`, decreasing in `a` |
| `polygamma(2, ·)` (`x > 0`) | `-2 Σ_k (x + k)^-3`, head sum and integral tail bounds | `pertBound`; `dev` from `ψ''` increasing |
| `expm1` | `exp x - 1`: `x Σ_k x^k / (k + 1)!` for `\|x\| ≤ 1/2` (`em1S`, relative precision near 0), else the `exp` enclosure minus 1 | 16 ulp (the library-function allowance of `elemUlps`) |
| `logaddexp` | `max(x, y) + log(1 + exp(-\|x - y\|))` | 16 ulp `+ 4u max(\|x\|, \|y\|)` (`ops_elem`: that form rounds `x - y`, `2u max`, and adds `max`) |
| `quantize` (MLX, affine round trip) | `w` | twice `ops_misc.quant_bound`: `2 (s (1 + 2^(b+1) u) + 4u (\|min\| + \|w\|) + 2 ulp(w))`, `s = (max - min) / (2^b - 1)` over the group (below); a step below `2^-22`: unchecked |
| `rms_norm`, `layer_norm` (MLX, also `_wview`; PyTorch documents no algorithm: unchecked) | `x_j / sqrt(mean x² + eps) · w`; `(x_j - μ) / sqrt(var + eps) · w + b` (sqrt enclosure) | `rmsBound`, `lnBound` with MLX's float32 accumulator (`ops_nn._norm_u`); `g ≥ 1`, a possible overflow, 0/0 rows, a nonzero term below `2^-102` on a flushing format (layer norm): unchecked (`ops_nn.norm_loose`) |
| `cumsum_vjp` (MLX) | the derivative of `Σ c_k cumsum(x)_k`: `Σ c_k` over `k ≥ j` (reverse: `k ≤ j`), `k = j` only when inclusive | `8 (L + 8) u Σ\|c\| + 10^-30` over the inclusive range (`scan_bound`: eight times the proved sum bound, so also a scan formed as an inclusive scan minus the element), plus `flushB` |

**Quantization.** `mx.quantize` documents `s = (α - β) / (2^b - 1)` (`α`, `β` the group's maximum
and minimum) and `ŵ = round((w - β) / s)`: the round trip is within `s / 2`. MLX's kernel
(`affine_quantize`, 0.32.5 and main) then makes the end of larger magnitude `e` a whole number
`q₀ = round(e / s)` of steps. A larger step keeps every value within `s / 2` of a level (at most
`3s / 4`: `|e| ≥ (2^b - 1) s / 2`); a smaller one has `|q₀| > |e| / s`, so `|q₀| ≥ 2^(b-1)`, and
shrinks the step by at most `s / 2^b`, which leaves the far end within `s (1 - 2^-b)`; float32 statistics, the
scale stored in the dtype and the dequantization's product and sum add at most
`2.0002 · 2^b u s + u (|w| + 2s) + 2^(b+2) u₃₂ s`, below twice the fuzzer's bound for every format
and `b ≤ 8`. Below a step of `2^-22` the kernel's scale floor (`1e-7`) may act: unchecked. MLX
0.32.4 starts the maximum at 0 (mlx#4775), so an all-negative group gets a step up to
`|min| / (2^b - 1)`.

**NaN inputs.** For an elementwise op whose rule is documented, a finite GPU value is `confirmed`
and NaN `within`: IEEE 754 section 6.2 (an operation on a quiet NaN returns NaN) for add,
subtract, multiply, divide, square, reciprocal, sqrt, rsqrt, exp, expm1 (IEEE 754 section 9.2),
log, abs, negative and remainder, `logaddexp`, and the `torch.maximum` / `torch.minimum`
documentation (a NaN operand is returned; documented special-value rules are decided in
`Fuzz/SpecialVal.lean`). `mx.maximum` / `mx.minimum` and `any` / `all` document no rule: unchecked. Sorting (`kSort`): MLX documents that
NaN values go at the end and NumPy, the reference, sorts them to the end; PyTorch's `sort` /
`argsort` documentation states no rule, so for `torch.*` NaN first is accepted too. Rows with
subnormals on a flushing format accept both the flushed and the IEEE order
(`ops_index.sort_check`).

**Further analysis facts taken as given:** each Taylor series converges to its function, π lies
in `piIv` (38 digits), `sin` and `cos` are 1-Lipschitz (`trigAt`), Stirling's remainder for real
`w > 0` is below the first omitted term (DLMF 5.11.10-11), the series of `P(a, x)` (DLMF 8.7.1),
`ψ''(x) = -2 Σ (x + k)^-3` (DLMF 5.15.1) with `(x + t)^-3` convex and decreasing (the integral
bounds of the tail), `P(a, x)` increasing in `x` and decreasing in `a`, `ψ''` increasing on
`x > 0`, `|cosh w| ≤ cosh(Re w)`. Fail closed: an enclosure that does not decide (`|Re z|` or
`|Im z|` above 80 for `sinh`), `polygamma` at `x ≤ 0`, any non-finite input of these ops, a
possible overflow.

**Tests.** `tests/test_lean_fuzz.py` confirms the known fuzz bugs of
`tests/fixtures/lean_fuzz/known.txt` and `known_public_large.txt.gz` (with the section B bench
cases mlx#4780, mlx#4605, mlx#4966-vjp, mlx#4755, mlx#4775 and PyTorch 2.9.1's expm1 and
logaddexp) and of the bug folders (`lean_fuzz.txt`, `lean_fuzz.txt.gz`; `airlean/bugdb.py`), does
not confirm near misses
within the bound, and never confirms outputs the fuzzer accepts; `test_fuzz_gate` and
`test_triage_hook` cover the gate and its call from triage; `tests/test_fuzz_tiers.py` the tiers.

## NaN origin and precision rules (`Nan/*.lean`, `NanCheck.lean`)

`lake exe nancheck` (`lean/NanCheck.lean`) decides the rules of `airlean nan-origin`
(`airlean/nan.py`) and of `analyze --precision` (`airlean/precision.py`); `airlean/nanlean.py`
sends one JSON request per question, floats as the integers of their binary64 bits. The
instruction-level searches whose observations `birth` and `site` decide run in Lean too
(`leaneval --births`, `--precision`; "Searches" below). None of these rules makes a finding
CONFIRMED or DEFINITE (`nan-origin` gives leads, precision-loss is SUSPECT). A failure of
`nancheck`, or an `error` answer, is exit 4 ("Tool failures").

* **Origin** (`Nan/Origin.lean`). Python reads the snapshots and sends, per launch of a process
  image, each binding's element type and access (from the AIR, `nan.binding_kinds`), whether its
  input snapshot is exact, its NaN/Inf counts, and for an output the counts among changed
  elements with the first such element's bits before and after (`nan._observe`). The counts are
  Lean's: `nonfinite` (`Nan/Count.lean` `count`) reads the snapshot bytes Python writes to files
  and classifies each element by `Sem.Float.isNaN` and `isInf`; `tests/test_nan_origin.py`
  compares it with a numpy rule on random bytes. `origin` names the first judged launch with
  clean inputs and a NaN/Inf output, the first launch with a NaN/Inf output that is not it, and
  the first that read a NaN/Inf; Python also asks it per launch so it can stop reading snapshots
  at the origin. `origin_named`, `judge_clean`, `judge_output` say what a named origin rests on;
  an output element that is not NaN or infinite in its format (by `Sem.FloatProof.classify`) or
  did not change is refused (an error).
* **Birth** (`Nan/Birth.lean`, `Nan/Ieee.lean`). For each instruction that made a NaN or Inf lane
  from finite operands, `birth` names the cause from the operation and the operand lanes'
  classes: `0/0`, `division by zero`, `remainder by zero`, `square root of a negative`,
  `overflow`, or nothing for other intrinsics. It refuses a NaN from `fadd`, `fsub`, `fmul`,
  `fma`, `fptrunc` or an integer conversion of finite operands, from `fdiv` unless both operands
  are zero, from `frem` unless the divisor is, and from `sqrt` unless the operand is negative:
  `birth_impossible` shows no IEEE execution gives it, so a refusal means the evaluator computed
  something IEEE arithmetic cannot (a tool failure). The flush of binary32 and bfloat16 denormals
  (`fp.ftz32`) is part of the model: a lane below binary32's smallest normal stands for itself or
  for zero (`Admits`).
* **Site** (`Nan/Precision.lean`). Per AIR line of a shadow run, Python sends the operation,
  format, threshold `k`, the counts of executions, lossy executions and crossings, and the worst
  crossing's operands, shadows, result and shadow. A shadow is exact (`[num, den]`, the rational
  value the shadow run computes in `Rat` for add, sub, mul, div, fma and fabs) or a binary64
  estimate (through sqrt, exp or log, or past 4,096 bits). `site` decides that the crossing
  crosses in `Rat` (`loses`, `loses_iff`: `|x - s| ≥ 2^(ulpExp(s) - p + k)`; an error otherwise),
  checks an exact witness (`site_exact`: the shadow is `opQ` of the operands' shadows), applies
  the rate rule (`n ≤ 4 bad`) and computes the cause (`causeOf`). The answer's `exact` says the
  stated error rests on exact shadows. The displayed bits (`lost`) are computed from the exact
  distance in `Float`.

**Searches** (`Nan/Run.lean`, `Nan/BirthRun.lean`, `Nan/ShadowRun.lean`; `nanlean.observe`).
Python writes the launch directory (`monitorlean.write_launch`, the precision threshold as the
case key `bits`); `leaneval` sets it up as for stage B (`Rec/FinderCase.lean`) and `--births` or
`--precision` runs it: the threads of each threadgroup in the interpreter's order (`GroupEval`
with the finder's lazy scheduling), with an observer after every instruction. `BirthRun` names
the lines that made a NaN or Inf lane from finite operands (at most 8) and whether their operands
are exact, following taint through registers, frames, phi moves, memory bytes and a SIMD group's
collectives; a vector register is tainted as a whole, so a birth may be called inexact where a
per-lane taint would call it exact. `ShadowRun` keeps a shadow per float register: exact in
`Rat`, or a binary64 estimate computed as Python's `math` would (an estimate that would raise
ends the shadow). A run stops at the first fault (sites and births after it are not seen) or at a
spin-wait on another threadgroup. A launch with a sparse buffer, or with a fast division and no
GPU reciprocal table, is not run (a note). The observers are not proved:
`tests/test_lean_nan_search.py` compares them with reference searches
(`tests/nan_search_reference.py`) on handwritten AIR and every committed leandiff case Lean runs
to the end.

**Tests.** Representative answers selected from a pool of 3,000 random images, 4,000 births and
3,000 sites covering every answer of each rule (36 origin, 80 birth, 31 site, and 3 refused-site
cases) are frozen as expected values (`tests/fixtures/nan_expected.json`,
`tests/test_lean_nan.py`).
The test also checks that every NaN or Inf the interpreter's own `fadd`, `fsub`, `fmul`, `fdiv`,
`frem`, `fptrunc` and `uitofp` make from special operands (zeros, denormals, extremes; every
format, flush on and off) gets a cause; `tests/test_nan_origin.py` and `tests/test_precision.py`
run with Lean deciding. The counts (over the snapshot bytes, and the shadow run's per-execution
loss) and the evaluator's values are observations, not checked.

## 32-bit index overflow (`Overflow/*.lean`, `OverflowCheck.lean`)

`python -m airlean.overflow` asks, per buffer access, whether the offset the IR computes with
wrapping 32-bit (or narrower) arithmetic can differ from the exact offset. `lake exe
overflowcheck` decides it by abstract interpretation with a checked result, and searches the
accesses it does not prove clean for SUSPECT reports ([overflow.md](overflow.md) is the user
guide).

### Model

`Overflow/Model.lean`: a register program (`Prog`: blocks of `Ins`, guarded edges with parallel
phi moves). A register holds `(ir, ex)`: `ir` represents the IR's `w`-bit value (`ir mod 2^w`),
`ex` the exact value on unbounded integers. Ring operations act on both. Extensions, divisions,
right shifts, bitwise operations and `min`/`max` read the canonical low bits of `ir` and the
value `ex` itself (`AOp.fx`), so a narrow value outside its type's range that is read as a
number makes the two differ. Branches read the IR. Sources are `havoc`s in a range; `assume`
blocks a path. `Reach` is the nondeterministic step relation.

### Lowering and the decision

`Overflow/Lower.lean` lowers one kernel (parsed from its `.ll` by the Lean parser, "AIR parser")
after `Overflow/Inline.lean` performs bounded inlining of same-module `noinline` helper functions,
with these ranges:
- kernel arguments, constant-buffer scalars and function constants are non-negative when
  signed; every source wider than 40 bits (loaded data and call results included) is below
  2^40 in magnitude;
- builtins have their ranges and relations (`lid < tptg`, `tgid < tgpg`, `tid < tpg`,
  `tid = tgid * tptg + lid`, `tgid * tptg < 2^32`);
- loaded data, call results and poison are any value of their type; an extension of one, or a
  division, shift or mask of one, is a new such value (no exact value to wrap from);
- a loop counter (a header phi stepped by the same loop-invariant `add`/`sub` on every back
  edge) stays in its type's range (`Cond.rng`);
- the offsets of an access are recomputed from their definitions at the access, so the branch
  conditions on the way bound them.

With a recorded launch, the thread and threadgroup ids range over the launch, and the
constant-buffer values and function constants are the recorded ones.

`Overflow/Analyze.lean` (not verified) computes block invariants (intervals; widening to the
type bounds after two visits; two narrowing rounds) and the largest set of registers whose
definitions read only that set and whose numeric reads fit the reading type (`anchFits`: no
variable `shl`; `sdiv`, `srem`, `ashr` on non-negative values). `Overflow/Check.lean` re-checks
both (`checkProg`, `cleanOK`); without that check no access is clean.

### Theorems

* `inv_sound`: the checked invariant holds in every reachable state.
* `clean_sound`: in every reachable state, every register of the checked clean set has
  `ir = ex` (`fx_eq`: an operation whose operands fit computes its exact value).
* `acc_exact`: so at an access whose offset register is clean and whose interval fits 64
  signed bits, `canonS 64 ir = ex`.
* `run_sound`: `run` executes one thread (havoc values from a witness, the corner threads of a
  recorded launch, or a default); every wrap it reports is a reachable state at that access
  with IR offset `≠` exact offset.
* `run_ni` (`Overflow/RunNI.lean`): the run's taint is sound. A finding the run marks untainted
  is found again with any other in-range values of the data havocs (loaded data; in a recorded
  launch also function constants and integer arguments whose values were not recorded); the
  run stops at a branch or `assume` on tainted data.
* `definite_sound`: so a wrap `definiteWrap` accepts (untainted, exact offset in
  `[0, cap - size]`, no `nsw`/`nuw`) is reached for every value of the loaded data.

`overflow.py` sends each kernel to `overflowcheck` (without a current executable: exit 4). An
access Lean proves clean is clean and is not searched (`KernelResult.lean_clean`). With a
recording, a DEFINITE overflow is printed only when Lean answers `definite`
(`overflow.lean_definite`): a corner thread of the recorded launch wraps, the wrap is
untainted, the exact offset is inside a buffer of at most `cap` bytes, and no operation on the
offset carries `nsw`/`nuw` (with `nsw`/`nuw` the wrap is undefined behaviour and the compiler
may compute the offset in 64 bits).

### The MAYWRAP search (`Overflow/Term.lean`, `Overflow/Solve.lean`, `Overflow/Search.lean`)

The search [overflow.md](overflow.md) describes runs in `overflowcheck`. `Term.lean` builds
hash-consed bit-vector terms with the simplifications of `airlean/symb/bv.py`; `Search.lean`
lowers each access's offset twice (the IR's `W`, the exact `E`) with the path and loop
conditions, the realism constraints and the coordinate descent of the minimal buffer.
`Solve.lean` decides a query as `symbcheck` does (next section): the formula with the quotient
facts (`Prog.withDivFacts`), CaDiCaL under a conflict limit, `unsat` only when Lean's LRAT
checker accepts the proof (`Prog.holds_of_check_divFacts`), `sat` only when the formula,
evaluated in Lean, holds on the model. A kernel's answer waits for every proof check; a
rejected proof is a tool error, never a result. Nothing in the search is proved: its reports
are SUSPECT, and no DEFINITE comes from it. `tests/test_overflow.py::test_search_matches_frozen_lean_answers`
pins the queries and reports against frozen Lean answers (`tests/fixtures/lean_answers/overflow.json`).

### Proofs of the lowering

**Integer binary instructions** (`Overflow/LowerProof.lean`). `binInt_spec`: if the IR
instruction (`Sem.IntSpec`, any flags) has a defined value, the instructions `binInt` emits turn
registers representing the operands mod `2^w` into one representing it; `ring_nsw`/`ring_nuw`:
the exact value stays the IR's across `nsw`/`nuw` `add`, `sub`, `mul`. (`Lower.lean` is total;
`Overflow/Inline.lean` proves structural properties `inlineCalls_zero_depth`,
`inlineCalls_preserves_kernels`, `inlineCalls_preserves_globals`, and `inlineCalls_other_fn`,
while semantic preservation of callee inlining is not proved.)

**The other constructs** (`Overflow/LowerSpec.lean`). `Lower`'s functions are total (operands,
conditions and `remat` take fuel, `gepWith` recurses on its indices, loops are bounded `for`s).
Proved in `binInt_spec`'s form: `getelementptr` against `Sem.Layout.gepOffset` (`gepWith_spec`,
with the lowering's layout resolving types as the module does, `ofModule_resolve`), casts,
`icmp` and `i1` conditions, `select`, `min`/`max` calls, constants, opaque values (the `±2^40`
realism range of wide sources is the hypothesis `DataFits`) and parallel phi moves.

Tested only: that `value`/`remat` of an SSA name returns the registers its definition wrote
(dominance), branches and loop-counter ranges, the assembly of blocks into a `Prog`, and a
theorem composing all of these for a whole kernel. The test cases include `ovf_vec_or` and
`ovf_bool_xor` in `tests/kernels/overflow_cases.metal`, two lowering errors the proofs exposed
(a vector `or` with a constant lowered as an `add`; `i1` arithmetic that read registers before
they were written).

### Limitations

* The lowering's per-construct rules are proved on the inlined IR, not callee inlining semantics
  (`Overflow/Inline.lean`) or composition into one theorem about a whole kernel, and the analysis
  (`Analyze.lean`) is checked, not verified. The link is
  `tests/test_lean_overflow.py`: the search never reports an access Lean proves clean, and every
  model it reports, run as a thread, wraps at the reported access.
* Intervals are not relational: an index bounded only through a sum with another variable
  (`i + j < n`) stays MAYWRAP.
* "Clean" is relative to the ranges above. It covers the accesses of analysed kernels only:
  pointers with no single buffer root, calls and inline loads of pointers are not accesses.
* Every operation the model does not have (floats, vectors of pointers, unknown calls) gives a
  source of the full range, never a value.
* A DEFINITE wrap is a wrap of the model; that the GPU wraps too relies on the lowering and on
  the absence of `nsw`/`nuw`.

## Bit-vector validity with a checked proof (`Symb/`, `SymbCheck.lean`)

A stage C DEFINITE (`--symbolic`) needs a per-finding theorem "for every value of the generated
bytes the fault happens", with no solver in the trust base. `Symb.solve` (`Symb/Solve.lean`)
decides bit-vector formulas: `valid`, `invalid` with a model, `unknown REASON` or `error`. Stage C
calls it in process (`leaneval --symb`, below); `lake exe symbcheck` answers the same formulas
from text (format and flags in `lean/SymbCheck.lean`), for the tests and the Python references.

**Formulas** (`Symb/Formula.lean`): a straight-line SSA program of bit-vector nodes (inputs,
constants, `add sub mul udiv urem sdiv srem smod neg and or xor not shl lshr ashr zext sext
extract concat ite eq ult ule slt sle`) and a 1-bit goal. `Node.sem` gives each node its
SMT-LIB QF_BV meaning with Lean's `BitVec` operations (`smtUDiv`, `smtSDiv`, `umod`, `srem`,
`sshiftRight'`, ...), the meaning `airlean/symb/bv.py` gives its terms (`bv.apply`).
`Prog.holds p env` says the goal is 1.

**Encoding** (`Symb/Encode.lean`): `Prog.encode` is a `BVLogicalExpr`, the input language of the
`bv_decide` bit-blaster in Lean's `Std`: variable `k` stands for node `k`, one constraint per
node relates it to its operands (signed division and remainder through one unsigned divider on
the absolute values), conjoined with the negated goal. `Node.constraint_ok`: the values the
semantics gives satisfy every constraint. `holds_of_unsat`: if the encoding is unsatisfiable,
`p.holds env` for every `env` (given `Prog.wf`: nodes read only earlier nodes, local widths).
`holds_of_verify`: if `verifyCnf p.cnf proof` (Std's `LRAT.check` on the parsed proof) is true,
the same, through Std's proved `LRAT.check_sound`, `AIG.toCNF_equisat`,
`AIG.Entrypoint.relabelNat_unsat_iff` and `BVLogicalExpr.unsat_of_bitblast`; `holds_of_check`
for any list of proof steps the checker accepts.

**Simplification** (`Symb/Simp.lean`, `Symb/Poly.lean`). `Prog.simp` gives each node, in order,
a representative: itself, an earlier node with the same value, or an immediate. It folds nodes
whose operands are all immediates, applies local identities (`Node.rule`: `x + 0`, `x * 1`,
`x &&& 0`, `x - x`, `ite` on a constant, ...; `Node.rule_ok`), merges a node with an earlier one
that has the same operation and operands after both were replaced by representatives
(commutative operands ordered, `Node.sem_canon`), and gives `add`/`sub`/`mul`/`neg` nodes a
polynomial in the other nodes (`Poly.norm`: sorted monomials, coefficients mod 2^w;
`Poly.eval_norm`, `Poly.eval_mul`, ...). A node whose polynomial is a constant, a single node or
the polynomial of an earlier node of its width is replaced by it (`SState.polyRep_ok`), so ring
identities such as `(x + 1) * y = x * y + y` never reach the SAT solver. The hash maps that find
earlier nodes are hints only: what they return is compared before use. `Prog.encodeS` is the
encoding over representatives with the constraints of replaced nodes left out (fewer
constraints cannot make a satisfiable formula unsatisfiable, so only the kept constraints and
the representatives' values need proofs: the invariant `Inv`, by `Array.foldl_induction`).
`holds_of_check_simp`: if Lean's LRAT checker accepts a proof for `p.cnfS`, the goal holds for
every environment.

**Quotients of products** (`Symb/DivFact.lean`). Before simplifying, `Prog.withDivFacts` adds,
for each `udiv` node `q = x * y / m` whose dividend is a `mul` node (or its zero extension) no
wider than `q`, the nodes of `(x < m ∧ y ≤ q ∧ 0 < y) ∨ goal` (both factor orders) as the goal.
The left side never holds (`x * y` wrapped is at most `x * y`, and `x * y / m < y`), so a proof
for the new goal is one for the old (`Prog.holds_of_withDivFacts`). The operands are read at
their own width and zero-extended by new nodes. CaDiCaL does not find this fact through 64-bit
multiplier and divider circuits (`tests/test_lean_symb.py::test_quotients_of_products`).

**The decision.** Simplify (`--plain` skips it), bit-blast with Std's `bitblast` and `toCNF`,
run the CaDiCaL that ships with the Lean toolchain (`bin/cadical`, binary LRAT, `--shrink=0`),
drop the proof steps not needed for the empty clause (`LRAT.trim` of Lean's `bv_decide`,
untrusted; `--no-trim` skips it), and answer `valid` only when `Prog.wf` and `LRAT.check` on that
CNF and those steps are true (`Prog.holds_of_check_divFacts`; `holds_of_check` with `--plain`).
For `invalid` the model CaDiCaL gives is decoded and the formula evaluated in Lean
(`Prog.goalBit`); a model that does not falsify the goal, or a proof the checker rejects, gives
`unknown` (tested with a solver that lies). `--timeout` (CaDiCaL's `-t`, default 60 s) and
`--conflicts N` (its `-c N`, deterministic) bound the work; reaching either answers
`unknown limit`.

**Trust base of `valid`:** the Lean kernel (the three standard axioms), the Lean compiler (it
runs `bitblast`, `toCNF` and `LRAT.check` as compiled code, as for every checker executable
here; no `implemented_by` or `extern` in that code beyond Lean core's), and the formula: that it
means what the caller intends. CaDiCaL and the parser are untrusted. Writing a `.lean` file per
query and proving it with `bv_decide` was not chosen: each such theorem depends on an extra
axiom (the compiler trusted through `Lean.ofReduceBool`), which the axiom audit rejects.

**Link to the Python.** `tests/test_lean_symb.py`: queries harvested from real stage C runs
(`AIRLEAN_SYMB_DUMP`, `tests/fixtures/symb_queries.q.gz`) and random formulas over every
operation at small widths, decided by enumerating every input with `bv`'s own evaluation, each
with and without `--plain --no-trim`; ring identities of 32- and 64-bit products against a sum of
monomials computed in Python, and non-identities. Verdicts must agree and every `invalid` model
must satisfy the query under `bv.value`.

### Stage C in Lean (`leaneval --symb`)

The whole stage C search runs in Lean: `Symb/SVal.lean` (values, poison sets, intervals),
`Symb/Engine.lean` (state, solver calls, checks, memory), `Symb/Intr.lean` (intrinsics),
`Symb/Exec.lean` (instruction semantics on the IR blocks, region merging, the depth-first path
loop and the budgets), `Symb/Search.lean` (the all-threads check, its confirmation and the
per-finding proofs) and `Symb/Sizes.lean` (symbolic-size mode: the contract's bounds and
narrowing, launch-shape splits). `leaneval --symb` reads a launch directory whose case holds
the options (and, in size mode, the symbolic parameters and the contract) and answers one JSON
line: verdict, stats, findings. Concrete values come from the evaluator's operations; an
approximate result is unknown. `airlean/symb/check.py` writes the launch directory and turns
the answer into findings. Without a current `leaneval` or without CaDiCaL, `--symbolic` stops
with exit 4 before the program runs.

**The search's solver** (`Symb/Enum.lean`). The engine's queries (path condition plus one
condition) are decided by enumerating the thread ids (and Booleans, and in size mode the host
sizes) that satisfy each level of the path condition, while a join evaluates at most a fixed
number of rows times nodes; an input ranges, per row, over what its conjuncts allow
(`v == e`, `v < e`), so a size an equation defines adds no product. The rest go to `Symb.solve`
under a conflict limit: `valid` (checked LRAT) is unsatisfiable, and an `invalid` model is
evaluated again (`Tab.value`). Rows are evaluated on 64-bit words where every width is 1 to 64
bits and every constant fits its width, else with `Term.lean`'s `apply` (`applyM_eq`,
`nodeCol_eq`: the same function). Work is counted deterministically (rows times nodes, and the
clause count of each solver query), so budgets do not depend on the machine's load. Size mode
narrows each host value to the bits its contract allows once the bound is proved under the
contract, and builds operations on narrowed values at the width their result needs
(`Symb/Narrow.lean`, the rewrites of `bv._narrow`).

None of the search is trusted. A DEFINITE needs the finder's DEFINITE hit on the witness
threadgroup (run in process) and a `valid` per finding (below). The Python engine it replaced is
the test reference (`tests/symb_ref/`, with the solver `airlean/symb/solver.py`):
`tests/test_symb_reference.py` checks equal verdicts, candidates, DEFINITE witnesses and
SUSPECTs on the `tests/test_symb.py` kernels, size mode and two MLX known bugs;
`tests/test_lean_symb_enum.py` (`lake exe symbenum`) replays checks the Python solver made
(`tests/fixtures/symb_enum_traces.txt.gz`) and edge cases, and requires the same path, the same
enumeration work, the same model and agreeing solver answers. The word evaluation is not
proved: a model is evaluated again, and an `unsat` only stops a path.

**The per-finding proof** (`Symb/Search.lean`'s `leanCheck`). After the finder reproduced a
candidate on the witness threadgroup, `leanCheck` asks `checkAir` first: the formula built from
the AIR (below). When Lean cannot build it, `faultQuery` fixes the witness's thread and group
ids (and the size values in size mode), takes the launch's constraints as hypotheses and the
candidate's path and fault condition as the claim, and `checkFault` asks whether hypotheses and
not-claim are unsatisfiable and whether the hypotheses alone are satisfiable (a proof from
contradictory hypotheses proves nothing); this formula is the search's terms translated by
`Term.lean`'s `Tab.query` (the Lean form of `bv.to_query`), which is not proved.
`details.symbcheck_path` says which formula was checked: `air` or `to_query`. DEFINITE needs
`valid`; otherwise the finding stays SUSPECT and `details.reason` says why (`invalid`: the fault
does not happen for some value of the unknown data; `unknown`). Lean refuting a claim the search
proved, or an `error`, is a tool bug (exit 4); the reverse is not, since Lean's evaluator reads
bytes the engine treats as unknown (a misaligned load, more than 64 candidate addresses).

### The formula from the AIR (`Symb/SymEval.lean`, `Symb/SymEvalProof.lean`, `symbcheck --air`)

`SymEval.formula` runs the witness thread itself, with `Sem.Eval`'s prepared program and
primitives (`Ops`), on registers that are known values, `w`-bit integers given by formula
nodes, or floats of unknown value. Its shared-memory accesses are events (`Prog.yieldShared`):
a load of bytes known for the whole launch reads them, any other load of a shared allocation
and a SIMD-group collective give a fresh input; an in-bounds store to an allocation without
known bytes continues; barriers and fences continue. A branch, switch or select on an unknown
condition, a division by an unknown divisor and a shift by an unknown amount follow the run
with every input 0 and record the condition as an assumption; the formula is the conjunction
of the assumptions and the fault condition (out of bounds against `Env.size`, a zero divisor or
`intMin / -1`). Anything else stops with `unsupported`: an unknown address, an unknown value
stored to private memory, calls of defined functions, atomics, float arithmetic on unknown
values beyond the basic operations, undef operands.

The concrete side is `SymEval.drive`: the same thread under `Eval.step`, with the rest of the
launch as an oracle (`react`). `formula_sound` relates the two runs by a simulation (`StepOK`,
`sstep_ok` per instruction from `Eval.step` unfolded per opcode, `run_ok`): if the formula holds
for every input, `drive` reaches the fault for every oracle. `concrete_sound_of_check` is the
same for the interpreter's primitives (`Concrete.ops`, through `intOK_concrete` and
`fltOK_concrete`) and a checked LRAT proof. The launch facts are not proved: `airFormula` builds
them (the AIR trimmed to the kernel, allocation sizes, known byte ranges, global addresses,
argument values, the launch geometry and witness ids) from `leaneval`'s case after setup.

Not built from the AIR, so checked through the unproved `to_query` translation: `undef-use`
claims, unknown values in private memory, vectors of unknown values, more than 64 MiB of known
bytes, and launches whose allocations differ from the engine's (`int-overflow` claims are built
from the AIR via `checkAir`).

## Prove mode (`Prove/*.lean`, `ProveCheck.lean`)

`airlean prove KERNEL.metal SPEC` (`airlean/prove.py`, [prove.md](prove.md)) answers whether a
kernel meets a user's spec for every input and every schedule: PROVED, REFUTED with inputs, or
UNKNOWN. `lake exe proveCheck` does the work:

* `Prove/Exec.lean`, `Prove/Codec.lean`, `Prove/Simd.lean`, `Prove/Run.lean`: the kernel's
  prepared code (`Sem.Eval.prepare` with `Concrete.ops`, the code the concrete evaluator runs) on
  symbolic values (scalars, pointers, vectors, and aggregates), `Symb.Formula` nodes over the input
  bytes (`Prove/Dag.lean`: hash-consed, constants folded, float operations as unknowns named by
  operation and operands). Inside each barrier interval, threads run until they exit, reach a
  barrier, or wait at a SIMD-group collective (`runEpochLoop`), forking at symbolic branches and
  merging paths at synchronisation points; waiting SIMD groups fire deterministically via
  `Prove/Simd.lean` (`symCombine`) and resume with per-thread footprints accumulated across the
  entire barrier interval (`combineTSum`), so the interval's `raceCheck` enforces `Phases.RaceFree`.
  Poison and faults of the concrete step become obligations. A load or store at a computed offset
  `(k + ext(y)) * n` (`indexOf`, any width of `y`, `zext` or `sext`) tests `y = j - k` at `y`'s
  width per element `j` (`gatherSel`), and `Dag.eq` compares `x + c` or `zext x` with a constant at
  `x`'s width. Without barriers, collectives and threadgroup memory the threads of all threadgroups
  run as one group; otherwise the threadgroups run one after another (`Ctx.groupsFrom`), each on the
  device bytes the earlier ones left, and no device byte one threadgroup writes may be read or
  written by another (`Ctx.crossRace`).
* `Prove/Spec.lean`: the spec language and its meaning as nodes over the bytes before and after
  the launch. `Prove/Launch.lean`: memory set up as `lake exe leaneval` does (including explicit
  Metal function constants via `--fc`), the symbolic launch, the concrete launch (`Sem.GroupEval`
  under `Sem.Group`'s default schedule), and `Dag.evalC` (every node's value on concrete memory).
* The goal `requires → obligations ∧ ensures` (either monolithic via `proveOKSym`, or split into
  per-obligation / per-`ensure` slices solved in parallel via `proveOKSliced` with `--jobs N`) is
  checked by `Symb.Prog.withDivFacts`, `Prog.cnfS`, CaDiCaL, and Lean's `LRAT.check`, so
  `Symb.Prog.holds_of_check_divFacts` gives it for every value of the inputs and of the float
  unknowns, hence for their true values.

**Proved** (`prove_sound`, `prove_sound_sliced`, `prove_sound_order_indep`, `prove_sound_grid`): a
PROVED answer means that on every input that has the launch's fixed bytes and meets the `require`s,
every complete execution of every threadgroup under any threadgroup schedule (`Phases.phased_det`),
any permutation of threadgroups (`order_exec_det`), and any concurrent grid-level interleaving of
all threadgroups (`grid_det_of_runFp`, via `Grid.grid_seq_det` and `Grid.tg_det`) has every thread
return, ends with the same final device memory (all accesses in bounds), and meets the `ensure`s.
The chain: `step_sim` (one symbolic step is `Sem.Eval.step` with `Concrete.ops`),
`decodeBytes_ok_codec`/`encodeBytes_ok_codec` (vector/aggregate byte codec), `symCombine_ok`
(SIMD-group and quad-group collectives match `Sem.Group.collAll`), `thread_sim` (paths with
feasibility pruning, loads, gathers, stores, scatters, merging), `runGroup_sim`/`runGroup_blocks`/
`groupsFrom_runs_fp` (collective rounds via `runEpochLoop_sim`, footprints via `RunFp`, and
`raceCheck` give `Phases.RaceFree`), `crossRace_disjoint`/`runFp_frame`/`grid_det_of_runFp`
(disjoint device footprints give order- and grid-interleaving independence), `prune_sound` and
`checkGoalArg_holds`/`sliced_goals_hold` (the checked LRAT proofs with `withDivFacts` make every
obligation and `ensure` true under `evalV_cons`), and `copySpec_val` (the copied `ensure`s have the
spec's values on the final bytes). `proveCheck` answers PROVED only after `proveOKSym` or
`proveOKSliced` (`Prove/Goal.lean`) passes.

**Trusted:** the spec's meaning is its elaboration (`Prove/Spec.lean`, `specPart`: the spec's
DAG, on which `Requires` and `Ensures` are evaluated); the model of AIR (`Sem`) and its parser.
A scheduler run that faults or deadlocks is outside the theorem (it is about executions
in which every thread halts; `loop_star` makes every clean `Group.loop` run one).

**REFUTED** needs no proof: its inputs are run by the concrete evaluator, and with `--gpu` on the
GPU. Random concrete runs are a second check. A kernel the symbolic evaluation does not model is
still run on random inputs, and a fault or a broken `ensure` there is REFUTED; a run that used a
value the semantics leaves open (`Th.unsure`: undef, an approximate result, uninitialised shared
memory, a collective's inactive lane) is not taken as a counterexample, since the GPU may not
repeat it. `proveCheck` reports its own times; `examples/prove/` holds kernels and specs to try.

## Coverage claims (`Coverage/Rules.lean`, `Coverage/Proofs.lean`, `CoverageCheck.lean`)

The counts of the coverage block every analysis prints ([usage.md](usage.md#coverage-block)):
M, N ("every threadgroup analysed with exact inputs") and every other line with its launches
are computed in Lean. `analyze.coverage` sends the recording and what the run gathered, without
judging it (`covcheck.run_claims`): each launch's key; the keys the filters chose and those
`--changed-since` left out; the analysis reports (key of the launch run, how its AIR was found,
stop, error, threadgroups run, time-limit flag, exact inputs); the stage A results (key, status,
exact inputs, why not replayable). Lean computes four facts per launch from these
(`AIRLean.Coverage.runFacts`, `Coverage/Run.lean`): what the filters did with it, the report of
its signature and whether that is the launch's own run, the recorder flag, and why stage A did
not replay it (Apple code); and the "GPU replay failed" line (`replayFailed`). `lake exe
coveragecheck` answers the counts (`AIRLean.Coverage.claims`: `classify` per launch, then the
lines) and decides `--require-coverage FRACTION` on N, M and the fraction as written
(`AIRLean.Coverage.below`, exact rational comparison). `Coverage.none_analysed`, the reason for
"none of the M recorded launches was analysed", is a count test on Lean's counts that
`nothing_iff` proves means no launch was analysed in any way.

There is no Python form of these rules (`airlean/covcheck.py` only sends what the run gathered
and reads the answer): a missing or stale `coveragecheck`, a crash or an answer that is not the
counts is a tool failure (exit 4).

**From the recording.** Lean reads every dispatch line (`Rec/Signature.lean`, with the reader of
`Rec/Recording.lean`), refuses launches that are not the recording's in file order (exit 4), and
takes from its own read each launch's threadgroups in the grid, `skipped`, its launch signature
and whether its code is Apple's. A run without a recording file (launches built in memory) is
written to a temporary one first. M is the number of the recording's dispatch lines, and every
"every threadgroup" claim compares the analysis's count with a grid Lean read.

**Launch signatures and Apple code** (`launchSigs`). Launches with one signature are those the
analysis runs once (`pipeline.launch_signature`): kernel, code identity (source, else library
path; linked functions and groups), dispatch kind, grid, threadgroup size, threadgroup memory,
`bytes` arguments, buffer index, length and offset, nil buffers, resources, pointer fixups,
tensor extents, function constants, bound textures and the `(unsupported)` origin words, each as
the reader gives it; sources and linked-function specs are compared by content. A report stands
for the launches of the signature of the launch it ran, found by its key; where one key names
launches of different signatures (an exec recorded before format 1.1), Python sends the report's
dispatch line and Lean computes its signature from it. Two launches with one identity (pid,
epoch, seq) count as "same kernel, shape and arguments", not toward N, since the report cannot
say which of them ran (`full_iff` asks for the launch's own run;
`tests/test_cli_coverage.py::test_coverage_of_launches_with_the_same_identity`). Apple code: the
library path, `caller_image` or `linked_libraries` under `/System/` (`pipeline.apple_origin`). A
coarser partition than Python's would let a report stand for a launch that was not run as it, so
`tests/test_lean_rec_read.py::test_launch_signatures` pins Lean's partition and flags to
Python's on every recording the tests ship and on lines that differ in one part each.

`runFacts_sel`: a launch the filters chose is counted by what the analysis did with it, one they
left out is a gap for that reason; `appleReplayed_replayed`: an Apple launch is on the "GPU
replay only" line only when a stage A result of that very launch ran (`ok` or `validation`) on
exact inputs.

**Link to the Python.** What the run gathered is collected in Python and trusted.
`tests/test_lean_coverage.py::test_run_facts` compares Lean's facts and counts with a Python
computation kept in the test on random runs (repeated keys, Apple code, filters, several stage A
results per launch) and the golden recordings. The rest of `tests/test_lean_coverage.py` checks
Lean's counts on every category of `tests/test_cli_coverage.py`, the golden recordings, and
random fact sets and every fraction test with M below 8 against frozen answers.

**Stage B support** (`Coverage/Support.lean`, `coveragecheck`'s `"support"` request). The static
scan of `python -m airlean.coverage --support` ([coverage.md](coverage.md#stage-b-support---support))
is Lean's: for each kernel of a `.ll` file, the arguments `Rec.Case.setup` cannot bind (kind
`other`, used), the instructions `Eval.prepare` compiles to a stop in the functions the kernel
reaches by direct calls, and the calls the finder does not model. A call is judged by the
dispatch the finder runs, not by a second list: a collective by `GroupEval.collOf`, a tensor
`run` by `Tensor.runSlots` / `convRun?`, a texture call by `Texture.call`'s name rules, any other
call by asking `leaneval`'s operations (`FastGep.ops` with `samplerOps`) for it with zero
operands, where a stop naming the function (`call of @f`, the intrinsic or its family) means
not modelled. Python only finds the files (a recording's AIR, a metallib's kernels) and prints
the table. `tests/test_lean_support.py` pins it against frozen Lean answers
(`tests/fixtures/lean_answers/support.json`) on every `.ll` file the tests ship and on handwritten kernels. It is a
planning report, not a claim about a run.

**Limits.** The claims are about the facts, not about the analysis that produced them: that a
report's threadgroup count is the number of threadgroups that ran whole, and that its inputs
were exact, is the stage B engine's. The rest of [coverage.md](coverage.md) (which shipped kernels
recordings exercised, `airlean/coverage.py`, aside from the static `--support` scan above) is a
planning report rather than a claim about a run and is not computed in Lean.

## Retiring Python reference engines

Lean (`lean/AIRLean/`) is the sole production decider and source of truth. During the port from
Python to Lean, earlier Python implementations were kept under `tests/*_ref*.py` as differential
test oracles. Once Lean's implementation is proved, mutant-tested (`scripts/lean_mutants.py`),
and cross-checked against hardware or LLVM 14, those reference modules are retired:

- **When Lean and a Python reference differ**: resolve the disagreement against real Apple
  Silicon GPU behavior (hardware probes in `research/probes/`) or LLVM 14 LangRef
  (`tests/fixtures/llvm14_answers.json.gz`), never by keeping a diverging Python shadow engine.
  If Lean was wrong, fix Lean and add a buggy/fixed regression pair; if the old reference was
  wrong, update the frozen answer fixture under `tests/fixtures/lean_answers/` and record the
  reason in `CHANGELOG.md` if any verdict moved.
- **Frozen Lean answers (`tests/fixtures/lean_answers/`)**: deterministic Lean outputs are saved
  as committed JSON fixtures (`overflow.json`, `select.json`, `support.json`, `air_info.json`,
  `air_lint.json`, `hazard_air.json`, `apicheck.json.gz`, `hazardcheck.json.gz`) so tests pin Lean directly without maintaining duplicate
  Python re-implementations.
- **Retired Python reference modules**: deleted 10 Python reference files under `tests/`
  (`overflow_reference.py`, `order_ref.py`, `taint_mutants.py`, `test_taint_mutants.py`,
  `air_lint_ref.py`, `hazard_air_ref.py`, `select_ref.py`, `air_info_ref.py`, `lint_ref.py`,
  `support_ref.py` — 2,812 lines removed) and switched the Stage B kernel/IR/FP regression suites
  (`tests/test_sem_ir.py`, `tests/test_sem_kernels.py`, `tests/test_regression_fp.py`) from
  dual-engine parametrisation to the single production Lean engine (`airlean.leanstageb`).
