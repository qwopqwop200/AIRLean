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

The final section lists additional support modules under `lean/AIRLean/`.

**The theorems are about Lean models, not about the whole tool.** They hold for the definitions in
`lean/AIRLean/`: models of AIR's integer, float and memory semantics, of a threadgroup's
interleavings and barriers, of Metal's command ordering, and so on. Some links from a model to the
code that runs are proved (the Lean replay scheduler for clean runs, `GroupSpec.loop_run`; the
monitor's step, `MonitorSound.mstep_o`; and Stage B's threadgroup loop invariants `runTg_defOK` /
`runTg_hz_mono` in `FinderSound.lean`, while Stage B's `Finder.runTg` concrete execution is
differential/parity-tested against the scheduler and the GPU). The others, listed under "Trust
base", are tested or measured, not proved: reading the recording, parsing the AIR, what the
hardware does. A bug in one of them can make a verdict wrong while every theorem stays true.

Contents:
- [Building](#building)
- [What Lean decides](#what-lean-decides): [Deciders and what each rests on](#deciders-and-what-each-rests-on), [SUSPECT by design](#suspect-by-design), [Tool failures](#tool-failures-exit-4), [How the deciders are tested](#how-the-deciders-are-tested)
- [Trust base](#trust-base)
- [Theorems](#theorems): [Concurrency and scheduling](#concurrency-and-scheduling), [Evaluator semantics](#evaluator-semantics-integers-floats-memory-parser), [Taint monitor and stage B finder](#taint-monitor-and-stage-b-finder), [Witness replay](#witness-replay), [Verdict rules](#verdict-rules), [Inter-dispatch ordering and the Metal API](#inter-dispatch-ordering-and-the-metal-api), [Numerics](#numerics-error-bounds-fuzz-nan-and-precision), [32-bit index overflow](#32-bit-index-overflow), [Bit-vector validity and prove mode](#bit-vector-validity-and-prove-mode), [Coverage](#coverage)
- [Conditions the stage B run must meet](#conditions-the-stage-b-run-must-meet)
- [Assumptions and gaps](#assumptions-and-gaps)
- [Per-finding trust records](#per-finding-trust-records), [Not done](#not-done), [Axioms](#axioms), and [Support modules](#support-modules)

## Building

```bash
airlean setup --lean            # lake build in lean/: the proofs and airlean-bin (12 runtime subcommands)
airlean doctor                  # whether airlean-bin and its shims are built and current
cd lean && lake build airlean-test   # test-only helpers and boundsgen
```

`lean/` is a Lake project on Lean 4.34.1 (~194k lines across 263 files under `lean/AIRLean/`,
~202k lines across 291 `.lean` files total; a cold `lake build` takes several minutes on Apple
Silicon and uses ~1.4 GB in `lean/.lake`) with no dependency beyond Lean core (no Mathlib).
`lean/lakefile.toml` defines **2 multicall `[[lean_exe]]` binaries** (listed in
[lean/README.md](../lean/README.md)):

- **`airlean-bin`** (the lakefile's `defaultTargets`, built by `airlean setup --lean` and
  `lake build`, dispatching **12 runtime subcommands** in `airlean.lean.exe.EXES` via POSIX shims):
  - **8 verdict-sealing subcommands** (write `AIRLEAN_SEAL_LOG` records verified by
    `verdictcheck`): `verdictcheck`, `airlean-check`, `hazardcheck`, `apicheck`,
    `symbcheck`, `fuzzcheck`, `overflowcheck`, and `leaneval` (`--symb`);
  - **4 non-sealing evaluator / prover / checker subcommands** (coverage counting, lead-only
    checks, taint monitoring, or standalone `airlean prove`): `coveragecheck`, `nancheck`,
    `monitorcheck`, and `proveCheck`.
- **`airlean-test`** (outside `defaultTargets`, not shipped in wheels, dispatching **12 test-only
  and code-generation subcommands**): `accesscheck`, `evaltest`, `memcheck`, `recread`, `intcheck`,
  `boundsgen`, `airparse`, `grouptest`, `floatcheck`, `shadowcheck`, `symbenum`, and `drtest`.

To reproduce the axiom audit counts directly on any checkout, run
`cd lean && lake env lean AxiomAudit.lean` (currently auditing `918` listed theorems and `61,553`
library constants across the compiled `AIRLean` library; `scripts/lean_forbidden.py lean` checks
all `291` `.lean` files including `lean/Cmd/`). Note that guard-level lemmas in
`Verdict/Guards.lean` (such as `violation_rule`, `diffexec_pass`, and `gpu_validation_pass`) are
rule-restatement theorems proving properties of the Lean guard predicates themselves rather than
end-to-end hardware soundness.

`airlean/lean/exe.py`
locates each Lean subcommand via its POSIX shim under `lean/.lake/build/bin/` (generated by
`airlean.lean.exe.ensure_shims` to invoke `airlean-bin` or `airlean-test`) and checks that its host
multicall binary is current (`airlean.lean.exe.require`); most callers run it through `airlean.lean.exe.run`, while
`airlean/engine/verify.py`, `airlean/lean/stageb.py` and `airlean/checks/prove.py` start their own process. A binary is current when
`lake build --no-build` says so (lake's content hashes of every module it imports). Each
subcommand runs as one process per run and answers request after request.

An installed AIRLean (no checkout) runs `airlean-bin` (with its 12 shims and `cadical`) carried by
its macOS arm64 wheel (`scripts/build_wheel.py`), and only when the SHA-256 hashes of the Lean
sources shipped next to it, of `airlean-bin`, and of `libleanshared.dylib` match what was recorded
at the build; it never runs lake.

`.github/workflows/lean.yml` scans the sources for forbidden constructs, builds the project,
checks exported proofs with `leanchecker`, runs `scripts/lean_interp_crosscheck.py`, runs an
8-mutant `--proof-only` subset of `scripts/lean_mutants.py`, and runs the axiom audit ("Axioms")
on every push to `main` or PR touching `lean/` or the Lean tooling/workflow files. The full 60-mutant campaign
(`scripts/lean_mutants.py --json` on `macos-26`) runs in the `mutants-weekly` job on a weekly
Sunday schedule (`cron: "0 4 * * 0"`) or via `workflow_dispatch`. The test suite builds the
production executables once per session (`tests/conftest.py`); each has its tests in
`tests/lean/test_lean_*.py`.

## What Lean decides

Python searches; Lean decides. Every CONFIRMED or DEFINITE finding needs a Lean decider: there
is no Python form of the rules they decide and no switch to turn them off.
`findings.guard_tiers` makes every other CONFIRMED or DEFINITE finding SUSPECT with
`details.lean` = `no checker: ...` (`findings.LEAN` has one entry per producer);
[findings.md](findings.md#tier-guards-airleanenginefindingspy) has the rule and
`tests/lean/test_lean_tiers.py` the list of places that set a tier. Lean also searches in two places:
stage B runs on the Lean evaluator (`Sem/Finder.lean`), and prove mode
([analyses.md#prove-mode](analyses.md#prove-mode-airlean-prove)) searches and decides in Lean. A search only proposes; the tier is the
decider's.

### Deciders and what each rests on

In the table below, "Proved" names the main theorems;
"Measured or assumed" names the hypotheses that are facts about the hardware or the input
("Assumptions and gaps"); "Tested only" names what links the decider to its inputs by tests, not
by proof.

| Verdict | Search | Lean decider | Proved | Measured or assumed | Tested only |
|---|---|---|---|---|---|
| Stage B faults: out of bounds, null or dead access, division by zero, `sdiv` overflow, `unreachable`, poison-like value used (DEFINITE, or CONFIRMED from it) | the Lean finder (`leaneval`, `airlean/lean/stageb.py`) | the witness replay (`airlean-check`) and, for the 9 kinds the monitor decides (`airlean.lean.monitor.MONITORED`: `oob-read`, `oob-write`, `div-by-zero`, `undef-use`, `uninit-read`, `int-overflow`, `inactive-lane-read`, `oob-tensor`, `oob-annotated`), the taint monitor (`monitorcheck`, or the finder's own run); each must keep the finding | `finding_definite_bits` and the scalar rules (`Sem/MonitorSound.lean`); vector, aggregate and `mfast` rules (`Sem/ShadowSound.lean`); `MemSh` flat/overlay/log, `loadSh`, `storeSh`, `callWrites` and `CollSh` (`Sem/MemShadowSound.lean`, `Sem/MemShadowOverlaySound.lean`); the finder's findings, shadow rules, `fnext`, `Tensor` preservation, access sets, `runTgStep`/`runTg`, and `RaceDet` vector-clock/benign/conflict checks (`Sem/FinderSoundFnext.lean`, `Sem/FinderSound.lean`, `Sem/FinderSoundSh.lean`, `Sem/Tensor.lean`, `Sem/RaceDetSound.lean`); `judge_confirmed`, `judgeNonResident_confirmed`, `proveCycleReplay_confirmed`, `unknown_approx`, `approxOps_udiv` (`Check/Replay.lean`) | A-REPLAY, A-OBE (spin releases), the reciprocal and math tables, the fp32 flush on the exact value | region/may-write tables, calls, end-to-end `mstep` / `RaceDet` replay induction; the evaluator against the reference interpreter ([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)) and the GPU; the recording reader |
| Stage B races, barrier divergence, misaligned access, inactive-lane and never-written values, stale tensors | as above | the witness replay (`Check/Race.lean`, `Check/SyncRace.lean`, `Check/Replay.lean`) | `racy_unordered`, `items_loop`, `exec_raceFree`, `judge_relaxed`, `judgeSync_sound`, `judgeRace_refuted`, `judgeRaceSync_confirmed` | A-RLX, A-SIMD (a pair inside one SIMD group is not taken), A-REPLAY | that `everyText` checks its conditions; that the trace changes no move |
| Stage C DEFINITE (`--symbolic`) | `leaneval --symb` (`Symb/Search.lean`, `Symb/Sizes.lean`) | `Symb.solve` (in `leaneval`; `symbcheck` answers the same formulas from text) with Lean's LRAT checker | `holds_of_check_opt`, `holds_of_opt_imm`; `concrete_sound_of_check_opt`, `concrete_sound_of_opt_imm`, `gepOK_concrete`, `privOK_concrete` for formulas built from the AIR (`oob-read`, `oob-write`, `div-by-zero`, `int-overflow`, symbolic-offset GEP and shared accesses, vectors/aggregates, scalar symbolic private `alloca` slots, helper calls); `tabQuery_eval_iff`, `tabQuery_unsat_of_check_opt`, `tabQuery_implies_of_check_opt`, `tabQuery_undef_use_sound`, `amem_cut_cells_spec`, `insPath_sound`, `vec_extract_insert_sound` (`Symb/TabSound.lean`) | none beyond Trust base | the recording reader, the Lean AIR parser, `Tab.cone` loop invariants, and the `Symb/Search.lean` launch/formula setup (unproved `to_query` fallbacks are capped to SUSPECT) |
| Inter-dispatch: dispatch race, host race, launch limit, GPU error, unwritten read | `airlean/hazard` (access sets from the Lean finder, `leaneval`) | `hazardcheck` | `definite_sound`, `verdictFast_eq`, `pairs_complete`, `race_definite`, `conflict_definite`, `capTier_strong` | A-CMD; the M4 ordering measurement (`hM4`) | the access sets and AIR facts Python sends |
| Metal API: use after free, concurrent use, validation | the recorder's events | `apicheck` | `definite_sound`, `excluded_access`, `concurrent_sound`, `residency_complete` | A-OBS, A-REPORT, A-RETAIN, A-RES, A-ACCESS | the AIR facts `quiet` and `uses` |
| Stage A and D CONFIRMED; tier guards, preview gate, hardware gate, verdict seal verification, known-bug labels, live validation, build-fail, kernel-identity, grid-axis wrap, AIR info | `airlean/gpu/check.py`, `airlean/gpu/diffexec.py` (its reference run is `leaneval`'s stage D mode), `airlean/engine/findings.py`, `airlean/engine/pipeline.py` (`check_launch`), `airlean/lean/{seal,airinfo}.py` | `verdictcheck` | `Verdict/Guards.lean`, `Verdict/Diffexec.lean`, `Verdict/StageA.lean`, `Verdict/StageD.lean`, `Verdict/Seal.lean` | the GPU observations; hardware profiles (`Verdict/HwProfiles.lean`); the 2^32 grid wrap | `Verdict/Py.lean`'s model of Python values |
| Float-CAS & sentinel lints DEFINITE | `verdictcheck` `lint` (`airlean/air/lint.py` asks and words the finding) | `verdictcheck` `lint` | `findings_sound` | none beyond Trust base | the Lean AIR parser |
| CONFIRMED from GPU observations alone (15 paths in `Observed.lean`: `gpu-error`, `worker-crash`, `metamorphic`, `boundary-rows`, `large-stride`, `large-tensor`, `ggml`, `fuzz`, `harness`, `call-order`, `non-interference`, `layout-replay`, `random-invariant`, `ggml-exact`, `fused-dag`) | the fuzzer, the bench, noninterference/layout/op checks, the ggml audit | `verdictcheck` `observed` | `confirmed_all` and one theorem per path | the observations | that a producer sends the runs it judged by |
| Fuzz value CONFIRMED | `airlean/fuzz` | `fuzzcheck` (the elements) and `verdictcheck` `observed` `fuzz` (the gate) | `judge_num_sound`, the bound theorems, `dotU_sound`, `rule_confirmed` | library ulps, flush slack, the exponential model, analysis facts | the Winograd tile term; addmm, masked and quantized underflow |
| 32-bit index overflow DEFINITE (`python -m airlean.checks.overflow` with a recording) | `overflowcheck`: the interval check, then a search (`Overflow/Search.lean`, CaDiCaL with checked LRAT) of the rest for SUSPECT reports | `overflowcheck` | `inv_sound`, `clean_sound`, `run_sound`, `definite_sound`, the lowering's constructs | none beyond Trust base | the Lean AIR parser; the composition of the lowering; the interval analysis (checked, not verified) |
| NaN origin, precision sites (leads and SUSPECT only) | `airlean/checks/nan.py` (snapshots); the instruction searches in Lean (`leaneval --births`, `--precision`) | `nancheck` | `origin_named`, `birth_impossible`, `site_reported` | none beyond Trust base | the snapshot counts; the Lean evaluator's values (`Nan/Run.lean`, not proved) |
| The coverage block, `--require-coverage` | `airlean/analyze.py` (`coverage`) | `coveragecheck` | `full_iff`, `accounted`, `below_complete`, `appleReplayed_replayed` | none beyond Trust base | the stage B report of a launch |
| `airlean prove`: PROVED | `proveCheck` | `proveCheck` | `prove_sound`, `prove_sound_sliced`, `prove_sound_order_indep`, `prove_sound_grid`, `proveEquiv_sound`, `proveEquiv_sound_sliced` | none beyond Trust base | the Lean AIR parser; the spec's elaboration |

No analysis uses an SMT solver: every SAT answer (stage C, the overflow search, prove mode) comes
from CaDiCaL with an LRAT proof that Lean's verified checker accepts, or is a model Lean evaluates.
`airlean verify CERT` runs the witness replay on one certificate (`Rec/Cert.lean`, `Check/Replay.lean`).

**Stage B's engine.** Stage B runs on the Lean evaluator alone (`leaneval`,
`airlean/lean/stageb.py`), with the launch set up in Lean (`Rec/FinderCase.lean`), the sample of
`airlean/engine/sampling.py` and the run limits of `airlean/engine/runopts.py`. A launch it does not take is not
analysed, with its reason (`airlean.lean.stageb.NOT_TAKEN`); a launch past
`airlean.lean.stageb.MAX_THREADGROUPS` = 4,096 threadgroups runs its first 4,096 and says so in its notes.
The Python interpreter in `tests/sem_ref` is the differential reference of the tests only
([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)). The finder only proposes: the tiers are the monitor's and the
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
| A value from an approximate operation in an address, branch or divisor | The replay makes it poison (`unknowns`, `approxOps`; theorems `unknown_approx`, `approxOps_udiv`, `approxOps_denormal`) and the monitor taints it (`apx`); only the GPU's measured tables (`--math`, `Sem/MathTab.lean`), reciprocal table (`--rcp`, `Sem/FastDiv.lean`, on verified FTZ profiles), and `Sem/SpecUlp.lean`'s conservative ULP intervals for ordered comparisons and integer conversions make such a value exact |
| A fault whose address or condition rests on memory read after an out-of-bounds store | A-REPLAY: the replay drops the store, then runs the threadgroup again with every load unknown (`unknownLoads_load`); a fault reached before the store, or one that rests on no loaded value, is still confirmed |
| A spin-wait released only by a later threadgroup | `obe_hang`: with room for one threadgroup it never ends, and the recording does not bound how many fit; the replay answers "cannot check" (`Model/Progress.lean`, `Check/Replay.lean`) |
| Schedule-dependent values | An atomic's returned value is tainted (`Atomics.rmw_old_values_differ`); a write/write of identical bytes is benign (`BenignRaces.flush_sound`) and never confirmed as a race; two accesses of one SIMD group are not taken (A-SIMD); a thread that returns before a barrier does not block it ([apple-gpu.md](apple-gpu.md) 1.4) |
| Data-only integer overflow, garbage times an exact zero, constant fill operands of inactive lanes | The monitor's rules: overflow poison that only reaches stored data is SUSPECT (`Rules.badUseTier`); garbage times an exact zero is tainted, not garbage (`mulSh`); a constant fill operand read from an inactive lane is tainted |
| A texture fault; a value read from a texture other than an in-bounds texel of a read-only texture made from a bound buffer | An out-of-range texture access is defined (MSL 2.2): no texture fault is claimed; other texture values are unknown (`texel_known`, `texel_exact`) |
| `precision-loss` | `nancheck` decides the site; the finding is a lead |
| A DEFINITE from GPU observations | An observation can only make a finding CONFIRMED (`verdictcheck`) |

Not by design, SUSPECT until the work is done ("Not done"):

| Class | Why it is SUSPECT now |
|---|---|
| A fault that rests on a fast fp32 division without a verified reciprocal table | Without `--rcp` (or on an unverified / non-FTZ hardware profile, or outside computed-divisor index paths), `airlean-check` keeps the quotient unknown; with `--rcp` on a verified FTZ profile it replays `FastDiv.fdiv` (`Sem/FastDiv.lean`) |
| A race in a kernel with incomplete/truncated sync traces, tainted control before a fence, or hardware-unobserved `mem_flags` mismatches | The replay judges races beside fences and ordered atomics (`Check/SyncRace.lean`, `judgeSync_sound`) whenever every replayed threadgroup finishes cleanly and the sync trace is complete; incomplete runs, truncated sync traces, and `mem_flags` without `mem_device` stay conservatively SUSPECT |
| A value-dependent `simdgroup_matrix` claim without the GPU's measured tables | Without `--math` the replay and the monitor take a product as unknown (`mmaUnknown`, `unknownSh`) |
| A replay past its limits | Configurable via `AIRLEAN_REPLAY_MAX_BYTES` (`--max-bytes`, default 256 MiB), `AIRLEAN_REPLAY_MAX_STEPS` (`--max-steps`, default 2,000,000), `AIRLEAN_REPLAY_MAX_MOVES` (`--max-moves`, default 2^28), `AIRLEAN_REPLAY_MAX_TRACE` (`--max-trace`, default 2^20), and `AIRLEAN_REPLAY_MAX_RELEASES` (`--max-releases`, default 1,024); call depth is hard-capped at 256 (`Prog.maxDepth`): "cannot check (limit: ...)" |

### Tool failures (exit 4)

A Lean decider never turns its own failure into a SUSPECT. The run stops with exit 4
([usage.md#exit-codes](usage.md#exit-codes)) when:
- an executable the run needs is missing or not built from the current sources
  (`airlean.lean.exe.require`, which names `airlean setup --lean`; in an installed wheel, its recorded
  hashes do not match);
- it crashes, times out or answers something that cannot be read, or answers `error` where its
  caller treats that as a failure (`monitorcheck` could not read the case, `nancheck`,
  `verdictcheck` rejects a request, `symbcheck` rejects a query); a module the Lean parser
  rejects leaves its findings "cannot check" instead;
- Lean disagrees with the search in a way that means an AIRLean bug (`airlean.lean.exe.disagree`): the
  replay refutes a finding the search called DEFINITE, the monitor gives SUSPECT or nothing in a
  complete run, a solver model does not satisfy the query, Lean refutes a stage C claim the
  search proved. Under pytest this raises `airlean.lean.exe.Mismatch` instead.

### How the deciders are tested

Each decider has two kinds of tests. Its answers on a seeded set of inputs are frozen as
expected values under `tests/fixtures/` (`lean_answers/*.json.gz`, `*_expected.json*`).
A changed answer fails its test until the fixture is
regenerated on purpose, with the reason in the commit. Where Lean's inputs come from code that is
not proved (the recording reader, the AIR parser, the facts Python sends), executable
differential tests compare the two sides (`tests/lean/test_lean_*.py`). Python names cited in Lean
proof comments and single-file rows of the theorem tables below are checked by
`tests/lean/test_lean.py::test_python_names_cited_by_the_proofs_exist` and
`tests/lean/test_lean.py::test_theorems_named_in_docs_are_proved`.

The Lean re-check of the known bugs, the golden cases and the controls is summarised in
[findings.md](findings.md#tier-guards-airleanenginefindingspy); its full record is
[benchmark.md](benchmark.md#lean-re-check-of-the-known-findings).

## Trust base

To believe a CONFIRMED or DEFINITE finding you trust the following. The Python search and
CaDiCaL are not on the list: a wrong proposal or a wrong SAT answer is rejected by the decider
(or ends the run with exit 4); it cannot by itself make a finding CONFIRMED or DEFINITE
(assuming the recorder, runtime/hardware, and facts/observations in items 4 and 6 are faithful).

1. **Lean's kernel and the three standard axioms** (`propext`, `Classical.choice`,
   `Quot.sound`). No proof uses `sorry`, `native_decide`, `bv_decide` or an added axiom
   ("Axioms" says how to check this).
2. **Lean's compiler and runtime (`libleanshared.dylib`).** The deciders run compiled code,
   including the LRAT checker of Lean's `Std` on SAT proofs. The project's code uses no
   `implemented_by`, `extern` or `unsafe` (`scripts/lean_forbidden.py`).
3. **Apple's AIR disassembler and Metal front end (`xcrun -sdk macosx metal-opt -S`, `metal`).**
   For metallib launches when the `.metallib` file is present on disk, `airlean-check` binds each
   witness certificate to the recorded library inside Lean (`AIRLean.Rec.Metallib`):
   `Recording.open` verifies the `.metallib` file's SHA-256 against the recording's library
   manifest (note that a missing `.metallib`, or under `AIRLEAN_UNTRUSTED` one outside the allowed
   `libs/` directory or over 256 MiB, appends a note in `Recording.open` rather than failing), Lean
   parses the `MTLB` container to extract the kernel's bitcode slice and checks its SHA-256
   (`bitcode_sha256`), and then invokes Apple's disassembler (`metal-opt -S`) to verify the textual
   `.ll` at `air_path` matches that bitcode after stripping module IDs (`Metallib.stripModuleId`).
   When a certificate records `bitcode_sha256`, a missing `.metallib` (or unset `libraryPath`) fails
   closed; when the `.metallib` is present on disk, v2 certificates must include `bitcode_sha256`
   (`metallibBitcodeRequiredOk` runs inside `if libExists`), whereas when the `.metallib` is absent
   (or `libraryPath` is unset), any certificate omitting `bitcode_sha256` falls back to `air_sha256`
   only. For runtime-compiled MSL source, the Metal compiler's source-to-AIR translation (`metal`) is
   likewise trusted.
4. **The recorder and the macOS/Metal runtime and hardware.** Recordings are captured by
   `airlean/record/interpose.m` (injected via `DYLD_INSERT_LIBRARIES`), which intercepts Metal
   API calls, snapshots buffers, and logs ordering events; GPU-observed verdicts (`CONFIRMED`)
   and hardware-measured tables/assumptions also trust the macOS/Metal driver, shader/API
   validation layers, and Apple Silicon hardware executing recorded launches and replays.
5. **The models.** The theorems say that a decider's rule is sound for a Lean model: of AIR's
   integers (LLVM 14 semantics on `BitVec`), floats (IEEE 754 with Apple's flush and rounding
   rules), memory, a threadgroup's interleavings, Metal's command ordering and API, and the
   numeric error of the library operations the fuzzer checks. A model that differs from Metal
   makes a theorem true and a verdict wrong. The models' hardware hypotheses are listed under
   "Assumptions and gaps"; most are measured ([apple-gpu.md](apple-gpu.md)).
6. **The links that are tested, not proved:**
   - the recording reader (`Rec/`), against the Python reader (`airlean/record/reader.py`) and the
     format specification ([recording-format.md](recording-format.md));
   - the AIR parser (`IR/Parse.lean`), against the reference parser in `tests/air_ref` and by
     printing and parsing again (`tests/lean/test_lean_parse.py`);
   - the Lean evaluator, against the reference interpreter `tests/sem_ref` (`python
     tests/leandiff.py compare`, [developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)) and bit-exact against the GPU
     (`tests/sem/test_sem_gpu.py`);
   - the facts and observations Python sends to a decider (access sets, AIR facts, GPU runs),
     each named in the "Tested only" column above;
   - the parts of the finder and the monitor that [Not done](#not-done) lists as tested only. Parallel threadgroup execution
     (`tg_threads > 1` in `Sem/EvalDriver.lean`) is kept out of the DEFINITE trust base:
     whenever a run that committed parallel threadgroups produces any finding (of any kind or
     tier), any `unwritten` use, or a stopped/nonterminating launch (`needsSeqRecheck`),
     `LeanEval.recheckPar` re-runs the same threadgroups sequentially (`tg_threads = 1`) and
     emits the result only when both runs agree (`status = "error"`, exit 4 on any mismatch;
     `LeanEval.recheckParVerdict_definite_agreed`).

## Theorems

All theorems in the compiled `AIRLean` library (`918` listed in `AxiomAudit.lean`, `61,553` library
constants audited) use only the three standard axioms, and all `291` `.lean` files (including
`lean/Cmd/`) pass `scripts/lean_forbidden.py` with no `sorry` and no `native_decide`
([Axioms](#axioms)). Each table row names a file under `lean/AIRLean/` and headline theorems in it.

### Concurrency and scheduling

| File | Theorem | Statement |
|---|---|---|
| `Model/Epoch.lean` | `final_unique` | In one barrier interval, if the threads' access sets do not conflict (no address written by one thread is read or written by another), every complete interleaving reaches the same final memory and thread states. |
| `Model/EpochSeq.lean` | `seq_sound` | The check the interpreter actually performs -- run the threads one after another and verify that the **measured** access sets do not conflict -- implies the hypothesis above, and the result of the sequential run is the result of every interleaving. |
| `Model/Phases.lean` | `epoch_det`, `phased_det`, `phased_seq_det` | The same conclusion for a whole kernel seen as a sequence of barrier-separated intervals, in a model where SIMD-group collectives (`simd_sum`, shuffles, ballot, prefix operations, ...) fire asynchronously per SIMD group inside an interval. Treating collectives as global interval boundaries would be unsound on hardware, so the model does not. |
| `Model/Atomics.lean` | `atomic_final_unique` | In one barrier interval, schedule independence (same final memory and thread states for every complete interleaving) also holds when some addresses are updated only by atomic read-modify-writes with pairwise commuting updates whose returned values are unused, or only by plain writes whose last values agree. |
| `Model/Atomics.lean` | `lastSame_of_same_value`, `atomicOK_of_op`, `AOp.comm`, `AOp.assoc` | The interpreter's same-value rule satisfies the write/write condition; RMWs with one commutative and associative operation satisfy the atomic condition; Metal's 32-bit `add`, `and`, `or`, `xor`, unsigned and signed `min`/`max` are commutative and associative. |
| `Model/Atomics.lean` | `rmw_old_values_differ` | The old values returned by RMWs are **not** schedule independent: two `atomic_fetch_add(&x, 1)` end with the same `x` but return `0`/`1` or `1`/`0`. |
| `Model/Barriers.lean` | `barrier_progress` | If every thread of a threadgroup executes the same number of barriers, every schedule terminates with all threads returned (no infinite execution, no stuck state). |
| `Model/Barriers.lean` | `barrier_deadlock` | If two threads execute different numbers of barriers, no schedule lets all threads return: every execution gets stuck after finitely many steps with a thread waiting at a barrier forever and another thread returned. |
| `Model/Barriers.lean` | `same_sites_no_report`, `apple_no_deadlock`, `apple_terminates`, `reach_apple_iff` | Threads with the same sequence of barrier call sites never wait at different sites at once (no `barrier-divergence` report); under the Apple scheduler (returned threads do not block) nothing deadlocks; with uniform barrier counts the Apple and specification schedulers have the same executions. |
| `Model/Grid.lean` | `grid_final_unique`, `grid_seq_det`, `tg_det`, `grid_phased_det` | Threadgroups sharing device memory: if every threadgroup alone is deterministic and their device footprints do not conflict, every interleaving of all threads ends in one state, the one the interpreter's threadgroup-by-threadgroup run reaches. A threadgroup whose interpreter run passes the per-interval race check is deterministic. |
| `Model/Simd.lean` | `lockstep_order`, `divergent_unordered` | Under the lock-step assumption A-SIMD: across a reconvergence point every instruction of the first part is issued before every instruction of the second, in every execution; the two arms of a branch can be issued in either order. |
| `Model/SimdOrder.lean` | `before_ordered`, `arms_both_orders` | The same two facts for instructions nested anywhere outside loops: if `i` is before `j` (a reconvergence point between them), no lock-step execution issues `j` before `i`; if they are in the two arms of one branch, both orders occur for any two active lanes. |
| `Model/SimdPhases.lean` | `phaseRaceFree_of_raceFree`, `epoch_det_sg`, `phased_det_sg` | `epoch_det` / `phased_det` with the interpreter's weaker race check `PhaseRaceFree`: two lanes of one SIMD group may conflict when a collective (or `simdgroup_barrier`) lies between the accesses. No lock-step assumption is needed: a collective fires only once every live lane of the group waits at it. |
| `Access/AccessSets.lean` | `safeB_iff`, `indepB_iff`, `crossB_iff` | The Boolean checks `accesscheck` runs on exported access tables are equal to the definitions (`Atomics.Safe` per barrier interval; `Grid.Indep` across threadgroups, and `CrossOK`: `Grid.Indep` or atomics only). |
| `Sem/GroupSpec.lean` | `loop_star`, `loop_run`, `run_unique`, `sched_indep` | The Lean threadgroup scheduler (`Sem/Group.lean`): a clean run under any schedule (every thread returned; no atomic, fence or scheduler note) is a complete execution of `Phases`'s model; if its access table passes `TableExcl`, it is the checked run `Phases.Run`, so every complete execution of the model, and every other clean run under any schedule, ends in the same thread states and memory. |
| `Sem/GroupSpec.lean` | `eval_loop_run`, `eval_sched_indep` | The same for the evaluator's threads (`Sem/GroupEval.lean`: the evaluator with thread-private memory, every shared access a scheduler request): a clean run with an exclusive table is `Phases.Run` of the model whose thread step is the evaluator's, and every clean run under any schedule ends with the same thread states (registers, private memory, collective marks) and memory. |
| `Sem/GroupSpec.lean` | `raceFree_of_table`, `tableExcl_iff`, `load_steps`, `store_steps`, `act_sim`, `fireSg_sim`, `fireBarrier_sim` | The steps: footprints recorded in the scheduler's table give `Phases.RaceFree`; a load or store of `n` bytes is `n` byte steps of the model; each scheduler move (request, collective firing, barrier) is a run of model steps. |
| `Model/Progress.lean` | `obe_terminates`, `obe_hang`, `obe_hang_needs_all` | Threadgroups launched in index order, at most `C` resident: if every spin-wait is released by an earlier threadgroup (or earlier inside its own), every execution finishes for every `C ≥ 1`; if `C` consecutive threadgroups each wait for a later one beyond them, none does; one threadgroup waiting for a later one is not enough for a hang. |
| `Model/BenignRaces.lean` | `final_unique_of_agree`, `flush_sound`, `pairwise_sound`, `recNew_last` | Plain writes to one word in one interval: if every writer's last value of each byte agrees, every interleaving of the same per-thread writes ends with the same word; `flush_ww`'s and `_same_value`'s checks on records that keep each thread's own last value per byte imply that. `Sem/RaceDetSound.lean` bridges `RaceDet`'s `flushWW`, `sameValue`, and `recMerge` directly to these theorems (`flushWW_benign_sound`, `pairwise_sameValue_sound`, `recMerge_eq_recNew`); full schedule replay correspondence over `RaceDet` runtime states remains tested. |
| `Model/BenignRaces.lean` | `word_snap_unsound`, `word_snap_fixed` | With the whole word as a thread's snapshot, `flush_ww` calls a two-thread byte race benign whose two interleavings end differently; the per-byte snapshot rejects it. |
| `Model/BenignRaces.lean` | `tas_final`, `tas_old_value_differs` | Any number of plain `if (p(flag)) flag = K;` instances, the loaded value used for nothing else: every complete interleaving ends with the flag `if p x0 then K else x0`. An instance that kept the loaded value ends differently in two schedules. |
| `Sem/GroupAll.lean` | `star_istart`, `raceFree_suffix`, `run_istart`, `exec_raceFree`, `loop_raceFree_all`, `tableExclB_iff` | If one execution passes `RaceFree` in every barrier interval (`Phases.Run`), every execution of every interval from every interval start of every execution passes it: no schedule has a race. For the scheduler: after one clean run whose table passes `TableExcl` (`tableExclB`), no execution of the threadgroup under any schedule has a race. |
| `Access/AccessGroup.lean` | `mem_badU`, `mem_badD`, `badU_nil` | `accesscheck` prints a byte of a barrier interval (`u`) exactly when the table's accesses to it, in table order, are not `Safe`, and a device byte (`d`) exactly when its accesses across threadgroups are not `CrossOK`. |
| `Sem/GroupTable.lean` | `accsOf_toLine`, `badU_nil_iff` | On the Lean scheduler's own table, `accesscheck`'s per-byte lists are `GroupSpec.accsAt`, so it prints no `u` line exactly when `TableSafe` holds. |
| `Model/PhasesLast.lean` | `epoch_detL`, `phased_detL`, `last_writer` | `epoch_det` and `phased_det` under `RaceFreeL`: every address is exclusive, or read by no thread with every writer's last value the same. |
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
| `Sem/MathTab.lean` | `ops_untabled`, `ops_tabled`, `ops_noExp2_untabled` | With the GPU's math tables (`--math`) the primitives change only the calls of tabled functions, give such a call the tables' value on every lane when `ftz == tableFtz` (`AIRLMT01` FTZ on Apple9, `AIRLMT03` non-FTZ on Apple11), and leave `exp2`/`fast_exp`/`fast_exp10` untouched in partial `AIRLMT02` (`hasExp2 = false`) tables. |
| `Sem/Texture.lean` | `texel_exact`, `readSh_false`, `decode_uint`, `store_uint` | In the stage B finder a backed texel read is exact only when no texture write or tainted region may have written the texel, its bytes were exact, the access is not tainted and the bytes loaded are the ones its buffer held at the launch's start; an unsigned texel reads as its little-endian channels and a write of an unsigned lane saturates, as in `texture.decode` and `texture.encode`. |
| `Sem/IntVProof.lean` | `ints_enc`, `binop_eq`, `binop_div_poison`, `binop_div_dividend`, `icmpV_eq`, `select_eq`, `cast_trunc`, `cast_zext`, `cast_sext`, `freeze_eq` | The `Val` entry points of `Int.V` on scalar operands (value or poison, width 1 to 64) equal the `BitVec` specification: `lift2` for operations that cannot fault, `liftDiv` for division (a poison divisor is `poisonUse`; a poison dividend is poison unless the divisor is 0). |
| `Sem/IntVProof.lean` | `lift_vec`, `lift_lane`, `lift_mismatch`, `binop_vec`, `select_vec`, `intrinsic_llvm`, `intrinsic_air`, `llvm_smax`, `llvm_sadd_with_overflow`, `air_mul_hi`, `air_extract_bits` | A vector instruction is the scalar one lane by lane (scalars replicated, vectors of different lengths `unsupported`); intrinsic names dispatch to `llvmIntr`/`airIntr`, and each modelled `llvm.*` and `air.*` integer intrinsic equals its specification. |

### Taint monitor and stage B finder

| File | Theorem | Statement |
|---|---|---|
| `Taint/TaintNI.lean` | `ni`, `definite_fault_real` | The interpreter's taint monitor (data taint, may-write taint of tainted branches' regions and of stores through tainted addresses, DEFINITE only with untainted condition and path): a fault it calls DEFINITE is a fault of every run that starts from the same exact bytes and finishes, whatever the generated bytes hold. |
| `Taint/TaintNI.lean` | `needs_termination` | "Every valuation reaches the fault" is false: another valuation can loop forever before it. |
| `Taint/TaintNIFull.lean` | `ni` | The same monitor on a small-step CFG semantics with any primitive operations, poison-like values, undetermined results (an oracle) and byte memory: a fault it calls DEFINITE ends every terminating run from a state that agrees on the exact registers and bytes, or that run faults earlier. |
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
| `Sem/ShadowSound.lean` | `selectSh_agree`, `extractElementSh_agree`, `insertElementSh_agree`, `shuffleSh_agree`, `extractValueSh_agree`, `insertValueSh_agree` | Lane-wise relational soundness (`ShdAgree`) of vector and aggregate shadow operations against concrete `Eval` values, covering scalar and vector `select`, `extractelement`, `insertelement`, `shufflevector`, `extractvalue`, and `insertvalue` (for matching-shape/size operands, `ValidCond` on `select`, and scalar elements on `insertelement`). |
| `Sem/MemShadowSound.lean` | `byteAt_fillBytes`, `byteAt_setBytes`, `scanBytes_spec`, `pagedScan_spec`, `pagedSet_spec`, `memSh_store_byte`, `memSh_load_bitsExact`, `memSh_exactIn_iff`, `memSh_taint_inexact`, `memSh_store_load_bitsExact` | Exact byte-array and paged-buffer specifications for `MemSh` in flat mode (`ov = none`): stored bytes read back with their exact tag; `MemSh.exactIn` is exact iff every byte in range is initialized with no bad/stale/gen/apx flag; when `MemSh.load` returns exact bits, every loaded byte has no `fGen`/`fApx` flag (and when `fBad` is clear, is initialized and not stale); and `MemSh.taint` makes every byte in range inexact. |
| `Sem/MemShadowSound.lean` | `leafFast_eq_load`, `loadSh_bitsExact`, `storeSh_sound`, `callWrites_sound`, `collShs_reduce_bitsExact`, `collShs_scan_bitsExact`, `collShs_mma_bitsExact` | Typed memory shadow soundness on flat memory maps (`ov = none`): `loadSh` / `leafFast`; `storeSh_sound` proves `MemSh.Flat` and backing-size preservation, outside-leaf framing (`lt.HasLeaf`), and single-`storeLeaf` collapse for a uniform shadow `.one x` without partial-init byte masks on a tiled tree (not non-uniform shadows, partial-init masks, or overlay mode); `callWrites_sound` proves `TaintedDiff` (modified bytes marked `fGen \|\|\| fApx`) when `pa.high = true` or `isSincos name = true` (not clean-path exact-value transfer for `memset`/`memcpy`/`frexp`); and `CollSh` soundness for SIMD-group reductions, scans, and `simdgroup_matrix` multiply-accumulate. |
| `Sem/MemShadowOverlaySound.lean` | `ovScan_spec`, `ovSetRange_spec`, `size_ovFlatten`, `byteAt_ovFlatten`, `memSh_flatten_flat`, `memSh_ov_byte_eq_flatten`, `memSh_ov_load_eq_flat`, `memSh_ov_exactIn_eq_flat`, `memSh_ov_leafFast_eq_flat`, `memSh_ov_loadSh_eq_flat`, `memSh_ov_setRange`, `memSh_ov_store_byte`, `memSh_ov_load_bitsExact`, `memSh_ov_exactIn_iff`, `memSh_ov_taint_inexact`, `memSh_ov_store_load_bitsExact`, `memSh_ov_leafFast_eq_load`, `memSh_ov_loadSh_bitsExact`, `materializeOverlay_spec`, `hzRec_log_spec`, `hzRec_log_replay_equiv`, `replayHzLog_valid_mono`, `replayHzLog_sets`, `replayHzLog_exact_bit`, `access_hzLog` | Soundness of `MemSh` in parallel-TG overlay mode (`ov = some _`) and access-set log mode (`log = some _`): proves `ShOverlay` page scanning/writing (`ovScan_spec`, `ovSetRange_spec`), exact equivalence of overlay-mode `MemSh` reads (`load`, `exactIn`, `leafFast`, `loadSh`) to the flattened `MemSh` (`ovFlatten`), lifted `MemSh` store/load/taint/exactness theorems (`memSh_ov_*`), exact semantics of `EvalDriver.commitPar`'s shadow merge (`materializeOverlay_spec`), and exact replay equivalence of parallel-TG `Run.hzRec` / `Run.access` logging (`log = some _`) with direct-mode `Hz` updates (`hzRec_log_replay_equiv`, `replayHzLog_valid_mono`, `replayHzLog_sets`, `replayHzLog_exact_bit`, `access_hzLog`). |
| `Sem/EvalModel.lean` | `evalSem_ok`, `regions_ok`, `rootsOKB_iff`, `eval_step_sim`, `eval_run_reach`, `eval_ni_bits`, `eval_ni_concrete` | Builds a total `TaintNIFull.Sem` instance (`evalSem`) directly from `Sem/Eval.lean` and `Sem/Concrete.lean` with proven byte encoding length, pointer provenance (`evalSem_ok`), exact divisor/overflow fault dependencies (`evalDeps`), CFG region closure (`regions_ok`), and decidable root-table checking (`rootsOKB_iff`); proves single-step and multi-step simulation of the single-function, private-memory evaluator fragment (`eval_step_sim`, `eval_run_reach`) and end-to-end `bitsMon` concrete noninterference (`eval_ni_bits`, `eval_ni_concrete`, under `StepOK`/`RunOK`, `ProgSim`, fixed private layout `pm0`, and `RootInv`/`SimCfg`/`rootsOKB`). |
| `Sem/FinderSound.lean` | `accessFnd_definite`, `nullFnd_definite`, `misFnd_definite`, `conv_definite`, `rawAcc_suspect`, `texFnd_oob_suspect`, `texFnd_race_definite` | The findings the stage B finder makes outside the monitor (shared, null, misaligned and texture accesses, unmapped raw addresses, the monitor's findings converted) are DEFINITE only on the monitor's basis (a racing read's use: on an untainted path, the race being the replay's; a texture race only when `exact = true` with rule `"race-texture"`), and never for an unmapped raw address or a texture out of range; an access through null faults in the replay's memory. |
| `Sem/FinderSound.lean` | `add1_defOK`, `add_defOK`, `addAll_defOK`, `sharedAcc_eq_some`, `sharedAcc_replay`, `act_fault`, `act_stop` | The run's table of findings never makes a finding DEFINITE that no rule made DEFINITE; a shared-memory access the finder refuses is out of bounds in the replay's memory (`Mem.access`) and one it accepts does not fault there, when the two tables have the same sizes; a fault the finder does not answer ends the run with an error, an interpreter stop as stopped. |
| `Sem/FinderSound.lean` | `hzRec_sets`, `hzRec_mono`, `hzRec_exact_bit`, `access_hzRec`, `flush_defOK`, `finalize_defOK`, `barrierCheck_defOK`, `simdBarCheck_defOK`, `tport_hz_mono`, `tport_defOK`, `tensorStep_hz_mono`, `tensorRun_hz_mono`, `tensorStep_defOK`, `tensorRun_defOK`, `runTgStep_defOK`, `runTgStep_hz_mono`, `runTg_defOK`, `runTg_hz_mono` | Access-set mask soundness in direct mode (`log = none`): `Run.hzRec` sets bit 1 (exact) or bit 2 (tainted) on every tracked byte in range, never clears any bit, sets bit 1 only when untainted, and `Run.access` records with `taint = s.rtaint` when `!s.quiet`. Run-loop invariants: `flush`, `finalize`, `barrierCheck`, `simdBarCheck`, every tensor port op (`tport_hz_mono`, `tport_defOK`), `tensorStep`, `tensorRun`, every move of `runTgStep`, and (on `.ok` returns) the full totalized threadgroup loop `runTg` preserve `DefOK ∧ PendingFndOK ∧ ThsOK ∧ WwOK` (under pure rule obligations `RuleOK P`, with `hfnext`/`htensStep`/`htensRun` discharged) and `HzValid` / `HzMono` unconditionally. |
| `Sem/FinderSoundFnext.lean` | `isFinderDefRule_in_ruleIdList`, `elemLoad_fndOK`, `elemStore_fndOK`, `elemPrivLoad_fndOK`, `elemPrivStore_fndOK`, `fnextFuel_resOK`, `fnext_resOK` | Structural soundness of the stage B finder's per-thread inner loop (`fnext` via `fnextFuel`) and shared/private element helpers (`elemLoad`, `elemStore`, `elemPrivLoad`, `elemPrivStore`): every DEFINITE finding emitted into `acc.fs` carries a registered non-suspect-only rule (`isFinderDefRule_in_ruleIdList`) and satisfies `FndOK P` under `RuleOK P`, while preserving `YieldOK P` and `PendAtOK P` across every step, discharging `hfnext` in `Sem/FinderSound.lean`. |
| `Sem/Tensor.lean` | `TProg.exec_preserves`, `anyCall_preserves`, `runMatmul_preserves`, `runConv_preserves` | Free-monad (`TProg`) relational/invariant preservation over `Tensor.Port` operations: any invariant `I` and reflexive-transitive relation `R` preserved by `port.ld`, `port.st`, and `port.edge` are preserved across `Tensor.anyCall`, `Tensor.runMatmul`, and `Tensor.runConv`, discharging `htensStep` and `htensRun` in `Sem/FinderSound.lean`. |
| `Sem/FinderSoundSh.lean` | `taintOne_not_bitsExact`, `ptrSh_not_bitsExact`, `racySh_not_bitsExact`, `raise_not_bitsExact`, `schedDep_rmw`, `partShadow_bitsExact`, `partVal_agree`, `partVal_trunc`, `partVal_and`, `partVal_lshr`, `partVal_ashr`, `partOp_trunc`, `partOp_and`, `partOp_lshr`, `partOp_ashr`, `untie_lane`, `untie_spec` | The finder's own shadow rules never give exact bits from an inexact input; a narrowed read of partly initialised bytes is exact only when the bits it keeps are, and the narrowing is `Sem.Int`'s `trunc`, `and`, `lshr` and `ashr`; stage D's `untie` makes an `fmin`/`fmax` exact only when the operand order and tie rule cannot change it. |
| `Sem/RuleIdsCited.lean` | `badRule_cited`, `raceRule_cited`, `decide_rule_cited` | The rule ids the finder computes for a bad value's use and a race, and stage D's, are ids of the table `ruleIds` (docs/findings.md "Rule ids"). |
| `Sem/EvalDriver.lean` | `parSeqAgree_findings_eq`, `hasDefinite_implies_needsSeqRecheck`, `recheckParVerdict_needs_agreed`, `recheckParVerdict_definite_agreed`, `recheckParVerdict_unrechecked_no_definite` | Contract for `leaneval`: any parallel-TG run containing any finding (of any kind or tier), any `unwritten` use, or a stopped/nonterminating launch (`needsSeqRecheck`, implied by `hasDefinite`) is accepted by `recheckParVerdict` only when the sequential (`tg_threads = 1`) recheck succeeded and agreed on all checked fields (`parSeqAgree`, including `findings`, `steps_per_threadgroup`, `memory`, `access`, `unwritten`, `simd`, and stop status); an un-rechecked parallel run cannot carry any finding or DEFINITE verdict. |
| `Sem/MonitorDriver.lean` | `run_add_definite_mono`, `run_add_definite_requires_definite`, `jsonOf_error_not_ok` | Contract for `monitorcheck`: `Run.add` never downgrades a DEFINITE finding and never produces a DEFINITE entry unless one was already DEFINITE or the added finding itself has tier `.definite`; an errored or unsupported run never reports `"status": "ok"`. |
| `Sem/SpecUlp.lean` | `ordKey_ofOrdKey`, `ordKey_le_top`, `ordKey_stepDown_le`, `ordKey_le_stepUp`, `enclose_mem`, `isFiniteBits_ofOrdKey`, `decodeRat_ordKey_mono`, `encloseRat_sound`, `encloseRat_mem_rat`, `fcmpIv_olt_sound`, `fcmpIv_ogt_sound`, `fcmpIv_ole_sound`, `fcmpIv_oge_sound`, `fcmpIv_overlap_none`, `ordKey_neg`, `fnegIv_sound`, `combineCorners_mem`, `fbinIv_corners_sound`, `fbinIv_rejects_fast`, `truncI_mono`, `fptoiIv_sound` | Order-preserving IEEE float-key bijection and certified rational ULP interval soundness (no host `libm` dependency in `evalCall`): `enclose` contains the nominal float value, `decodeRat_ordKey_mono` links exact rational order to `ordKey`, `encloseRat_sound`/`encloseRat_mem_rat` prove that every finite float whose exact rational value lies in a certified `Fuzz` rational interval `[lo, hi]` lies inside the widened float interval, `fnegIv` soundly encloses IEEE negation, `combineCorners`/`fbinIv` enclose the four corner evaluations (`fbinIv_corners_sound`, not interior points directly) and refuse `reassoc`/`afn`/`fast` (and `arcp` on `fdiv`), ordered comparisons (`olt`/`ogt`/`ole`/`oge`) decided by `fcmpIv` prove `ordKey` ordering (`fcmpIv_*_sound`), for overlapping intervals `fcmpIv` never returns `some true` for `.olt` or `.ogt` (`fcmpIv_overlap_none`), and `fptoiIv_sound` guarantees identical integer truncation across finite floats (`isFiniteBits = true`) in the interval via `truncI_mono`. |
| `Sem/PackedFloat.lean` | `fp4E2M1_roundtrip`, `fp8E4M3_finite_roundtrip`, `fp8E5M2_nonnan_roundtrip`, `fp8UE8M0_nonnan`, `fp4E2M1_rtz_roundtrip`, `fp8E4M3_finite_rtz_roundtrip`, `fp8E5M2_nonnan_rtz_roundtrip`, `fp8E5M2_finite_sat_roundtrip`, `fp8E4M3_inf_saturates`, `fp8E5M2_inf_saturates`, `fp4E2M1_inf_saturates`, `fp8UE8M0_mx_scale_positive_finite`, `fp4E2M1_mx_plane_nibble_roundtrip` | Packed macOS 27 FP4/FP8/MX scale formats (`E2M1`, `E4M3`, `E5M2`, `UE8M0`): RNE/RTZ/saturating round-trip identities, ±Inf saturation guarantees (`sat = 1` for E4M3/E2M1; both modes for E5M2), positive finite MX scale decoding for non-NaN codes `0x00..0xFE` (`0xFF` is qNaN), and FP4 MX-plane nibble packing/unpacking round-trip. |

### Witness replay

| File | Theorem | Statement |
|---|---|---|
| `Check/Replay.lean` | `judge_confirmed` | The replay confirms a fault finding only if no thread of the run made a choice (undef, `undef` handed to the scheduler, approximate value, inactive lane, barrier divergence), the run stopped at a fault of the witness thread at the finding's line (the line the fault request carries), and the fault is the claimed one (`same`). |
| `Check/Replay.lean` | `approxOps_udiv`, `approxOps_denormal`, `unknownLoads_load` | The replay's primitives give poison for a `udiv` of 32 bits whose dividend is in `[2^32 - 128, 2^32)` and for an fp32 operation with a denormal operand, where the primitive itself does not fault; after a dropped store, a private load that does not fault gives poison of its type. |
| `Check/Replay.lean` | `unknown_freeze`, `unknown_approx`, `unknownHook_mono` | In the replay's program (`unknowns`) a `freeze` gives its operand unchanged (poison stays poison, an unknown value, never a choice) and an approximate instruction gives poison of its type whatever its operands; once a rewritten instruction gave poison, the evaluator hook says so for the rest of the run (the thread `chose`, so no poison use is confirmed on it). |
| `Check/Race.lean` | `hb_char`, `noBarB_spec`, `racy_unordered`, `judge_confirmed`, `judgeScoped_confirmed` | In a replayed run with no fences and relaxed atomics only, happens-before (program order and threadgroup barriers, transitively closed) relates two items only when the first comes first, both are of one threadgroup, and they are of one thread or a barrier of that threadgroup fired between them; `racyB` (two accesses touching a byte, one writing, not both atomic, of two threadgroups in device memory or of two SIMD groups of one threadgroup with no barrier between) implies neither happens before the other; the race judge confirms only such a pair, one access the witness's at the claimed line and allocation, two plain writes only when each is its thread's last write of the byte and the bytes differ; `judgeScoped_confirmed` extends this to cross-threadgroup device races when only threadgroup-scoped synchronization ran (`devOrders = 0`). |
| `Check/Relaxed.lean` | `hb_fwd`, `eco_fwd`, `coherent`, `atomicity`, `hb_relaxed`, `judge_relaxed`, `scopedHb_le_overHb`, `overHb_same_tg`, `scopedHb_same_tg`, `judgeScoped_relaxed` | In a model of MSL's atomics on the replayed run (reads-from the last write, modification order in run order, synchronises-with from release to acquire atomics and fences, barrier order), happens-before and the coherence order go forward in the run, so the run is coherent and read-modify-writes are atomic; with no fence and relaxed atomics only, happens-before is `Race.HB`, so a race the judge confirms is a data race of the model. In the scoped model (`Scope`: `threadgroup` vs `device`), `OverHb` conservatively over-approximates `ScopedHb` across every valid reads-from relation `rf` (`scopedHb_le_overHb`), threadgroup-only synchronization cannot relate distinct threadgroups under any `rf` (`overHb_same_tg`, `scopedHb_same_tg`), and every pair confirmed by `Race.judgeScoped` is a `ScopedDataRace` under every valid `rf` (`judgeScoped_relaxed`). |
| `Check/SyncRace.lean` | `syncHb_le_overHb`, `checkCutB_sound`, `judgeSync_confirmed`, `judgeSync_sound` | Full fence (`atomic_thread_fence`, thread/threadgroup/device scope) and ordered-atomic (`acquire`/`release`/`acq_rel`/`seq_cst`) happens-before race judge on sync-annotated traces: `OverHb` conservatively over-approximates `SyncHb u rf` across every valid reads-from relation `rf` (`syncHb_le_overHb`, including intra-threadgroup barrier/collective+fence chains and arbitrary release sequences); the linear-time certified cut checker `checkCutB` proves non-reachability in `OverHb` (`checkCutB_sound`); every pair confirmed by `judgeSync` passes `racySyncB`, `wwSyncOK`, `atClaimSync`, and is a `SyncDataRace u rf` under every valid `rf` (`judgeSync_confirmed`, `judgeSync_sound`). |
| `Check/Replay.lean` | `judgeRace_refuted`, `judgeRaceScoped_confirmed`, `judgeRaceScoped_refuted`, `judgeRaceSync_confirmed`, `judgeRaceSync_refuted` | A race claim is refuted only from an exact, complete run of the witness's threadgroup alone that is evidence for every schedule (`everyText`: no atomic, fence, note or unknown value, lawful memory, `tableExclB`) and in which the judge finds no unordered conflict with the claimed access; `judgeRaceScoped` applies the scoped judge (`Race.judgeScoped`), and `judgeRaceSync` applies `SyncRace.judgeSync` when fences or ordered atomics ran (`orders ≠ 0`, requiring `allDone = true` and `syncTrunc = false`). |
| `Check/AccessList.lean` | `items_of_zipAll`, `move_step`, `loop_adds`, `items_loop` | The items the race judge reads are the scheduler's: for a threadgroup run from `Group.start` whose trace did not fill up, `Race.items` of the final (or stopped) state's trace and log is exactly what the run's moves did, in order: each answered load, store and atomic as its request names it (threadgroup, thread, line, bytes, size, write, atomic, stored bytes) and each barrier firing; a faulting or refused move adds nothing. |
| `Check/Replay.lean` | `judgeRace_confirmed`, `judgeBarrier_confirmed`, `judgeSimdBarrier_confirmed`, `judgeTexRace_confirmed`, `judgeMisaligned_confirmed`, `judgeTensorScope_confirmed`, `judgeTensorUniform_confirmed`, `judgeDiff_confirmed` | A race finding is confirmed only from a run with no value choice and no store the replay drops gone past (`knownValues`) whose items `Race.judge` confirms; barrier divergence only when the scheduler fired a barrier while the witness threadgroup's threads waited at two sites, one the claimed line, under `knownValues`; SIMD-group barrier divergence only when the witness lane waited at a `simdgroup_barrier` at the claimed line while another lane of its SIMD group was at a different collective site, a threadgroup barrier, or already returned, under `knownValues`; an intra-threadgroup texture race only when `knownValues` holds, no atomics/fences/spins/`simdgroup_barrier` ran in the witness threadgroup, and two recorded in-bounds texture accesses conflict on the claimed texel in the same `mem_texture` epoch (`texConflict`) with one being the witness thread's access at the claimed line; a misaligned access only when the witness thread made an access at the line whose address is not a multiple of the align, under `knownValues`; a `tensor-op-scope` mismatch only when the witness thread reached the claimed `run` line with the claimed SIMD-group counts under `knownValues`; a `tensor-op-uniform` violation only when the witness thread entered the claimed `run` line while another live thread of its execution scope waited elsewhere under `knownValues` (note: `judgeSimdBarrier_confirmed`, `judgeMisaligned_confirmed`, `judgeTensorScope_confirmed`, and `judgeTensorUniform_confirmed` verify `knownValues ths = none` and the witness thread's recorded field — `r.sgbar`, `r.hits`, `r.tscope`, and `r.tuniform`, respectively — while scheduler population of those fields lies outside those theorem statements); an inactive-lane or never-written value only when two runs that give it all zero and all one bits both finish with no unknown value at all (`valueChoices`) and leave different device memory. |
| `Check/Replay.lean` | `aliasLoc_view`, `aliasLoc_out`, `aliasMem_load`, `slotAt_load` | Views of one `MTLBuffer` (views with logical lengths, one buffer bound in two address spaces) share its bytes: an access in a view's bounds is made at its offset in the allocation that holds them, so what one view writes the others read; an access outside the view's bounds stays the view's (it faults with the view's bounds); every access of the replay's shared memory goes through that map. A load the replay makes as usual that touches the 8 bytes of a pointer the host stored (an argument buffer) is a load of a pointer at their first byte. |
| `Check/GpuAddr.lean` | `gaPtr_raw`, `gaAddr_some` | An access through a raw GPU address is moved only when the address lies in a recorded `MTLBuffer` range, to that range's allocation at the address minus the range's start; `ptrtoint` gives a raw address (the GPU's), never the replay's own encoding of a pointer into an allocation. |
| `Check/PoisonBranch.lean` | `step_pure`, `joinLeaf_self`, `joinLeaf_cases`, `joinLanes_get`, `join_cases` | A step of an instruction `pureOp` takes makes no event but a fault and leaves the memory, function, callers and call depth as they were; a value two paths' registers join to is their common value, or poison or undef, lane by lane in a vector; a scalar joined with itself is itself. |
| `Check/Replay.lean` | `judgeStale_confirmed`, `mmaUnknown_elems`, `judgeNonResident_confirmed`, `judgeNonResident_refuted`, `proveCycleLoop_confirmed`, `proveCycleReplay_confirmed` | A stale-tensor use is confirmed only from two runs that are both evidence, of which the first read slack at the line, leaving different bytes in the tensors' storage; a `simdgroup_matrix` product's two elements are poison whatever they were, the vector's other lanes kept. `judgeNonResident_confirmed` proves `choices ths notes = none`, empty `past` on every thread (`∀ r ∈ ths, r.past = #[]`), and a witness thread `wit` with `0 < r.hits`; `judgeNonResident_refuted` proves the same `choices`/`past` guards plus `fin = true` and `r.hits = 0` on `wit`. For `infinite-loop`, `proveCycleLoop` dynamically enforces read-only loads, no volatile/side-effecting ops, and no undef/approx/poison choices at runtime, while the theorems `proveCycleLoop_confirmed` and `proveCycleReplay_confirmed` specifically prove `t0.stack = []` (for `proveCycleReplay`), a repeated block-entry state `t.pc = snapPc` with `t.regs` matching `snap` under `replayValEq`, and disjoint `loaded`/`stored` private-allocation sets (`∀ a ∈ loaded.toList, stored.contains a = false`). |
| `Check/Texture.lean` | `texel_known`, `exactLanes_uint`, `access_write`, `answer_none` | In the replay a texel read is a known value only when the bytes it loaded are all initialised and still the bytes its buffer held at the launch's start, and then an unsigned texel's lanes are its little-endian channels; a texture write answers no value and no unknown one (it changes no memory the replay reads); events without a texture or sampler handle are answered as before. |

### Verdict rules

| File | Theorem | Statement |
|---|---|---|
| `Verdict/HwProfiles.lean` | `testedProfiles_rules_subset`, `testedProfiles_sources_subset` | Generated from `airlean/hw/profiles/*.json` (`scripts/sync_hw_profiles.py`): every committed Apple Silicon chip/macOS profile's `verifiedRules` and `verifiedSources` are verified at compile time to be subsets of `measuredRules` (`Verdict/RuleIds.lean`) and `measuredSources`. |
| `Verdict/Guards.lean` | `violation_suspect`, `violation_apple`, `violation_rule`, `violation_unknown_source`, `decideTier_rank`, `gate_rank`, `HardwareProfile.supports_unmeasured`, `hwGate_rank`, `hwGate_tested`, `hwGate_partial_caps_unverified`, `hwGate_untested_measured`, `hwGate_untested_measured_evidence`, `hwGate_unmeasured`, `known_mem` | The tier guard (`findings.tier_violation`) passes every SUSPECT finding, fails every CONFIRMED/DEFINITE one about Apple code or from a producer without a rule, and is otherwise its producer's rule; neither the guard, the preview gate, nor the hardware build gate (`findings.cap_untested`) ever makes a tier stronger. On a tested build whose profile supports `f`, `hwGate` leaves `f` unchanged; on a partial profile that omits a rule/source/tag `f` rests on, or on an untested build, it caps CONFIRMED/DEFINITE findings resting on `usesMeasuredEvidence` (`measuredRules` in `Verdict/RuleIds.lean`, `measuredRules_subset`, plus hardware-model-dependent sources `diffexec`, `fuzz`, `op-cpu-check` and `measured`/`math_tables` tags) at SUSPECT and leaves specification-only rules untouched (`HardwareProfile.supports_unmeasured`, `hwGate_unmeasured`). A known-bug label is an entry of the table it is matched against (Lean's entries and the request's), and nothing that decides a tier reads that table. |
| `Verdict/Guards.lean` | `sem_oob_inside`, `diffexec_pass`, `gpu_validation_pass`, `gpu_nondeterminism_pass`, `hazard_pass`, `launch_pass`, `gridLosses_wrap` | What a passing finding rests on: an interpreter DEFINITE OOB access inside its live allocation fails; a CONFIRMED stage-D mismatch has the exact path without caps, the format signature without a blocking cap, or a confirmed merged-load model; stage A's CONFIRMED needs exact inputs and a message (OOB) or a differing buffer (race); a dispatch race needs an M4-observed unordered relation and conflicting bytes; a grid-axis-wrap DEFINITE needs a recorded grid axis of at least 2^32 threads on which fewer threadgroups execute than are launched, the two counts it reports. |
| `Verdict/Diffexec.lean` | `signature_far`, `signature_near`, `sig_real`, `decide_confirmed`, `misConfirmed_matches` | Stage D's decision: the format signature means the GPU's bits are more than 1/8 off read in the output's format and a nonzero value near the expected one read in the other format; such an element is a real mismatch; CONFIRMED rests on one of the three conditions above. |
| `Verdict/StageA.lean` | `validation_confirmed`, `nondet_confirmed` | Stage A's CONFIRMED: an OOB report about this kernel, on exact inputs, not late, after a sure replay, and not by GPU address in a kernel that may form pointers; a nondeterministic race on exact inputs without atomics, pointer fixups or OOB reports. |
| `Verdict/AirFacts.lean` | `atomicsOf_false`, `nondet_atomics_free` | The premises verdictcheck reads from the kernel's AIR itself: "no atomics" means no atomic instruction, no atomic or system-coherent intrinsic and no call to code outside the module (unknown code is never "no atomics"); a CONFIRMED nondeterministic race rests on that scan of the `.ll` file. |
| `Verdict/StageD.lean` | `exact_element`, `caps_nil`, `atomics_cap_blocks`, `found_confirmed`, `found_exact` | Stage D's comparison of bytes, read from files: an exact mismatch is an element whose written bytes are all exact and deterministic and differ; no cap means a module known to be atomics-free, no pointer fixup, no tainted branch or address, no stopped thread and no tensor operation; a CONFIRMED finding rests on the atomics-free module (or, on the approximate path, a confirmed merged-load model); `gpu-interp-mismatch` needs no cap and every threadgroup run. |
| `Verdict/Replays.lean` | `triage_confirmed`, `fill_observed`, `live_confirmed` | The replays' premises: the validation triage confirms only on exact inputs after a sure replay with a matching report about this kernel at the claimed offset; the neighbour fill observes only past the end of a fully known MTLBuffer after its four runs; a live report is CONFIRMED only as the run's first, an out-of-bounds kind, not Apple code and one code under its kernel name. |
| `Verdict/BuildFail.lean` | `build_fail_definite_requires_non_apple_and_exit`, `build_fail_recovered_is_suspect` | A `DEFINITE` kernel build-failure verdict requires a non-Apple library/caller, a non-zero program exit, and an exit stderr matching the recorded build failure; a recovered feature probe (`exit_code = 0`) is always `SUSPECT`. |
| `Verdict/Observed.lean` | `failing_nil`, `confirmed_all`, `gpu_error_confirmed`, `large_stride_confirmed`, `large_tensor_confirmed`, `ggml_confirmed`, `harness_confirmed`, `call_order_confirmed`, `non_interference_confirmed`, `layout_replay_confirmed`, `random_invariant_confirmed`, `ggml_exact_confirmed`, `fused_dag_confirmed` | A CONFIRMED from GPU observations alone holds every condition of its producer's rule (note: these theorems prove that the executable decider enforces every condition of its checklist, not that the checklist itself is physically sufficient for hardware soundness): a GPU-only error is library-internal 3/3, absent on the CPU and reproduced in a fresh process; a large-stride trigger is wrong past the 32-bit limit, its control exact below it, wrong again in a fresh process; a large-tensor test fails 3/3 on the GPU and passes on the CPU; a ggml outcome is a reported kind, the same on a re-run at the same location (Lean's, from the records), with an `ok` control for a case Lean reads as large-offset from its spec; a target-harness mismatch is an exact comparison on finite inputs reproduced 3/3 on the GPU and in a fresh process while CPU passes; a call-order mismatch (`op(pA); op(pB)` vs solo `op(pB)`) is non-atomic on finite inputs, 3/3 consistent, solo consistent, CPU sequence clean, and reproduced by a two-call repro in a fresh process; recorded-op outside-view non-interference and contiguous-copy layout mismatches are 3/3 consistent with A/B/A/B stability and fresh-process reproduction (and exact-op, finite inputs for layout replay); random-op invariant violations use only the four exact non-statistical invariants (`range`, `permutation`, `zero-support`, `same-seed`) with 3/3 GPU failure, CPU pass, and fresh-process reproduction; ggml exact-design and strided-vs-contiguous mismatches require an order-independent exact op, bounded integer fill, exact CPU consistency, non-zero exact diff, 3/3 reproduction, and fresh-process reproduction; a compiled-vs-eager fused-DAG mismatch (`fused-dag`) requires Lean `fuzzcheck` `kDag` confirmation on finite inputs with eager baseline within the interval bound, 3/3 reproduction, and fresh-process reproduction. |
| `Verdict/FuzzGate.lean` | `rule_confirmed` | A fuzz value finding the gate confirms has a hard (or documented-tie) mismatch reproduced 3/3, a CPU backend that passes (or, under half-precision arbitration, a float32 CPU path that passes an exact design), a fresh-process repro, and an element `fuzzcheck` confirms wrong on the GPU and within the bound on the CPU. |
| `Verdict/Lint.lean` | `findings_sound`, `findings_eq_pred` | The float-CAS lint's DEFINITE: each finding is an equality `fcmp` at its line, on the result of a `float` compare-exchange call at its CAS line, tested by a conditional branch of the same function. |
| `Verdict/SentinelLint.lean` | `ofFunction_sound` | Every identity-sentinel lead emitted by `ofFunction` corresponds to a max/min reduction call in the function whose reported `(dir, fkind, bits)` satisfies `isFiniteSentinelBits`. |
| `Verdict/KernelIdentity.lean` | `match_is_clean`, `lazy_never_definite`, `ambiguous_never_definite`, `definite_sound` | A matching pipeline source is always `clean`; lazy evaluation (`mx.fast.metal_kernel`) and ambiguous brackets are never `DEFINITE`; a `DEFINITE` `kernel-identity-mismatch` requires non-empty non-matching sources, non-Apple code, eager execution, an unambiguous bracket, and exactly one dispatch in the call. |
| `Verdict/Select.lean` | `gridLossAxes_pass`, `merge_strongest`, `mergeNew_won`, `capStrong_rank`, `multiFill_definite` | The candidates and selections Lean makes: every grid-loss candidate is a loss the tier guard recomputes (fewer threadgroups run than launched); a merge keeps, for every finding, one of its key at least as strong; a stage-D finding replaces only weaker ones of its key; a cap never raises a tier and leaves no CONFIRMED or DEFINITE where it applies; a DEFINITE survives the multi-fill re-runs only when each ran and saw it DEFINITE. |
| `Verdict/Seal.lean` | `verifySeals_ok`, `verifySeals_empty_rejects`, `verifySeals_confirmed_needs_confirmed` | The verdict seal log (`AIRLEAN_SEAL_LOG`, `verdictcheck` `verify_seals`): when verification succeeds, every CONFIRMED/DEFINITE finding in the report has a matching seal record written by an authorized Lean decider of its producer, of the same kind, at least as strong a tier, and matching kernel, AIR line, rule, and triage `observed` tag when required; an empty seal log rejects any strong finding, and a CONFIRMED finding requires a CONFIRMED seal record. |
| `Verdict/Trust.lean` | `forFinding_decider_nonempty`, `forFinding_theorems_nonempty` | Every finding's `details.trust` record names a non-empty Lean decider and at least one proved theorem (`verdictcheck` `op = "trust"`; syntactic non-emptiness check only — does not prove that the listed theorem entails the finding). |
| `Rec/DeciderCert.lean` | `fuzzVerdict_verified_iff`, `observedVerdict_verified_iff`, `tierAllowed_iff`, `checkFuzz_verified`, `checkFuzzWithSeal_sound`, `checkObserved_verified`, `checkApiPure_verified`, `checkHazard_verified`, `checkOverflowPure_verified` | Decider certificate verification (`airlean verify` for `fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, `overflowcheck`): `tierAllowed` requires explicit `"definite"` or `"confirmed"`; `checkFuzz_verified` proves `AIRLean.Fuzz.answerAll req` returns `"confirmed"` (and `checkFuzzWithSeal_sound` derives the corresponding `fuzzcheck` `Seal.Record`); `checkObserved_verified` proves the 4-way disjunction (`Observed.missing p req = some []`, `BuildFail.answer req` returning `tier = "definite"`, `KernelIdentity.answer req` returning `tier = "definite"`, or `Verdict.violation f = none`, with `checkObservedWithSeal` never minting a seal for `op = "guard"`); `checkApiPure_verified` and `checkHazard_verified` prove the existence (`∃`) of a definite/confirmed entry in the verified payload (without tying it to the finding's specific line, kernel, or rule in the theorem statement); and `checkOverflowPure_verified` proves hash/parse/lower provenance (`air_sha256` matches `Sha256.hash airBytes`, AIR parsing, and kernel lowering — not the overflow wrap predicate itself in the theorem statement). |
| `Rec/Cert.lean` | `inputBindingOk_sound`, `tierFieldOk_v2_sound`, `metallibBitcodeRequiredOk_v2_sound`, `extentEntryDiffer_v2_missing` | Witness certificate binding provenance (schema v2): every input entry must match recorded `index`, explicit `buffer_id`, and `length` (`inputBindingOk_sound`), `finding.tier` must explicitly name `"definite"` or `"confirmed"` (`tierFieldOk_v2_sound`), every v2 metallib certificate must bind a non-empty `bitcode_sha256` (`metallibBitcodeRequiredOk_v2_sound`), and omitting `"extent"` when the recording records a tensor extent fails closed (`extentEntryDiffer_v2_missing`). |
| `Rec/Sha256Proof.lean` | `ch_eq`, `maj_eq`, `rotr_spec`, `word_big_endian`, `toBytes_size`, `finish_size`, `hash_size`, `hexDigit_valid`, `block_eq_compressWords`, `nist_empty_block`, `nist_abc_block`, `nist_448bit_blocks`, `nist_896bit_blocks` | Verification of `Rec/Sha256.lean`: proves FIPS 180-4 round identities (`Ch`, `Maj`, 32-bit `rotr`), big-endian word packing, 32-byte digest length and lowercase hex-digit invariants, and kernel-checked NIST FIPS 180-4 compression vectors on `Sha256.rounds` / `Sha256.block`. |
| `Rec/Blobs.lean` | `unshuffle4_shuffle4` | The 4-byte transpose codec (`shuffle4`/`unshuffle4`) used by `.blobs` storage is a lossless involution on every byte array. |
| `Rec/Recording.lean` | `missingSeqRuns_valid` | Every inclusive missing-sequence run `(a, b)` emitted by the non-rejecting structured gap collector (`Recording.gaps` / `recordingGaps`) is non-empty (`a ≤ b`). |
| `Sem/RaceDet.lean` | `vcCovers_empty`, `vcCovers_singleton_iff`, `vcCovers_singleton_self`, `WordSlot.size_eq_toArray`, `WordSlot.toArray_push`, `WordSlot.any_eq_toArray`, `WordSlot.foldl_eq_toArray` | Equivalence of the inline `WordSlot` (0/1/2-record inline fast path) and singleton `VC` vector-clock representation with array/map semantics. |
| `Sem/RaceDetSound.lean` | `vcCovers_join_iff`, `vcCovers_mono`, `hbLevel_mono`, `syncFence_hb_mono`, `syncFence_local_no_cross_tg`, `syncAtomic_hb_mono`, `barrier_hb_mono`, `sameValue_iff`, `byte_mergeSnap`, `recMerge_eq_recNew`, `flushWW_agree_implies_flushOK`, `flushWW_benign_sound`, `pairwise_sameValue_sound`, `info_benign_not_full`, `info_benign_same_not_aread`, `conflict_benign_not_definite`, `conflict_definite_sound`, `recStep_detects_conflict` | Soundness of `Sem/RaceDet.lean`: vector-clock join/monotonicity and happens-before monotonicity across fences (`syncFence_hb_mono`, plus `syncFence_local_no_cross_tg` showing threadgroup-scoped fences never add cross-threadgroup happens-before), atomics (`syncAtomic_hb_mono`), and barriers (`barrier_hb_mono`); direct bridge of `RaceDet.recMerge`, `RaceDet.sameValue`, and `RaceDet.flushWW` to `Model/BenignRaces.lean` (`recMerge_eq_recNew`, `flushWW_benign_sound`, `pairwise_sameValue_sound`); and conflict-detection / classification soundness (`info_benign_not_full`, `info_benign_same_not_aread`, `conflict_benign_not_definite`, `conflict_definite_sound`, `recStep_detects_conflict`). |
| `Sem/TensorProof.lean` | `contiguousStrides_positive`, `elemOff_lt_span`, `elemOff_injective`, `elemOff_contiguous_injective`, `bitOff_injective`, `frag_injective`, `frag_bounds`, `index_injective`, `coopCoord_injective`, `slice_positiveStrided`, `slice_inBounds_parent`, `elemOff_addCoord`, `slice_backingElemOff_eq`, `slice_elemOff_lt_parent_span`, `slice_elemOff_injective`, `slice_compose_inBounds`, `slice_compose_baseOff`, `elemByteOff_byteSized`, `elemPtrAddr_bounds`, `elemPtrAddr_aligned_injective`, `elemPtrAddr_injective`, `slice_elemPtrAddr_eq`, `slice_elemPtrAddr_bounds`, `slice_oob_witness` | Injectivity and bounds soundness of Metal 4 tensor layouts: positive non-overlapping strided and contiguous layouts (`TensorLayout`, `elemOff`, `bitOff_injective` across all `DT` formats), cooperative tensor layouts (`Tensor.frag`, `Tensor.index`, `coopCoord_injective`), tensor `slice` layout preservation, composition, injectivity, and OOB-slice witness existence (`slice_positiveStrided`, `slice_elemOff_lt_parent_span`, `slice_compose_baseOff`, `slice_oob_witness`), and element-pointer backing-address bounds and injectivity (`elemPtrAddr_bounds`, `elemPtrAddr_injective`, `slice_elemPtrAddr_eq`, `slice_elemPtrAddr_bounds`). |
| `IR/WF.lean` | `wfCFG_terminators_sound`, `isWF_sound` | Structural well-formedness of parsed/transformed AIR modules: every checked function block is non-empty, ends in a terminator, has unique labels/parameters, places phis first, and jumps only to defined block labels. |

### Inter-dispatch ordering and the Metal API

| File | Theorem | Statement |
|---|---|---|
| `Hazard/CmdOrder.lean` | `checker_complete`, `tracked_closure`, `ordered_complete`, `definite_sound`, `eventsMonotonicB_host`, `m4BarrierBetween_single`, `m4BarrierBetween_trans`, `m4Direct_ordered`, `texBarrier_scope_ordered`, `texBarrier_bufferScope_insufficient` | The ordering rules `hazardcheck` decides with find every ordering the program sets up with same-queue Metal 3 fences, monotonic events, MLX fence kernels, tracked resources, host synchronisation, texture-scoped barriers (`MTLBarrierScopeTextures`), and stage-/position-/visibility-exact Metal 4 barriers and fences (using queue order `CBInfo.queued`), in either direction, under the hypotheses listed below; so a pair whose verdict is "unordered" has no ordering in `CmdOrder.SpecE` or `M4Ord` (under A-CMD), even through completions only the recorder saw. |
| `Hazard/HeapAlias.lean` | `aliasOverlap_exact_sound`, `aliasOverlap_disjoint_none`, `aliasRaceTier_sound` | Physical-memory aliasing across distinct `MTLBuffer` objects on a shared `MTLHeap` (placement offsets and `makeAliasable` reuse): exact overlap maps aligned relative byte offsets to the same physical address, disjoint ranges never alias, and `DEFINITE` aliased races require exact overlap, an unordered verdict, and a differing witness byte in a measured relation. |
| `Api/ApiRules.lean` | `definite_sound` | A DEFINITE `use-after-free` (`uafTier`) is one: a buffer was freed or a Metal 4 command allocator was reset (`allocator_reset`) while a command buffer with unretained references that runs and whose work reads or writes it had not finished, and whatever the program learnt by then (event values, completions), some execution consistent with that and with the recording runs the command buffer's work after the free/reset (`UseAfterFree`). |
| `Api/ApiRules.lean` | `excluded_status`, `excluded_seen`, `excluded_signal`, `excluded_access` | The cases the rule makes SUSPECT or drops can lack such an execution: a status read that says done; a command buffer that is it or queued behind it seen done before the free; a signal in one of them that alone explains an event value the program waited for; a command buffer that only keeps the buffer bound (a stale binding, `useResource`) is no use at all. |
| `Api/ApiRules.lean` | `concurrent_sound`, `residency_complete` | In the recorder's encoder lock protocol a "concurrent" event means two different threads inside the encoder's methods at once; with complete residency information (`resWhy`), every resource Metal made resident for a launch (encoder, command-buffer, queue, or global `ResScope`) is one the recorder counted. |
| `Api/ApiRulesCheck.lean` | `uafRows_sound`, `validationRows_sound` | Each row `lake exe airlean-bin apicheck` prints is the rule's verdict on the release and command buffer it names; each validation row is a curated message of its kind. |
| `Hazard/CmdOrderFast.lean` | `ge_plus`, `closed_star`, `verdictFast_sound`, `acyclic_of_acyclicB`, `verdictFastCached_eq` | The verdict `hazardcheck` computes for a pair (edges from hash tables of the trace, a search accepted only once its result is checked closed, with per-encoder `ReachCache` memoization proved equivalent to `verdictFast`) says "unordered" only when `CmdOrder.verdict` does, and `acyclicB` certifies that `GE t mw false` has no cycles. |
| `Hazard/HazardRules.lean` | `race_definite`, `threads_definite`, `tgmem_definite`, `tgmem_suspect_works`, `gpu_error_confirmed`, `host_definite`, `unwritten_definite` | Each tier `hazardcheck` gives a dispatch-race, launch-limit, gpu-error, host-race or unwritten-read finding holds the observations its rule names; DEFINITE dispatch-race pairs are unordered on a certified-acyclic, event-monotonic trace and conflict on a byte known to differ, in a relation and direction measured on M4 (a named hypothesis). |
| `Hazard/CmdOrderExact.lean` | `reach_sub`, `edge_ge`, `verdictFast_ordered` | On a trace with distinct ids and strictly ordered tracked groups (checked), every edge `hazardcheck` builds is a `GE` edge, so its "ordered" is `CmdOrder.verdict`'s too. |
| `Hazard/HazardPairs.lean` | `quick_ordered`, `pairs_complete`, `hostTierW_fence`, `hostTierW_other` | `hazardcheck` reports every dispatch-race candidate pair (two operations on one buffer that may conflict) that `CmdOrder.verdict` does not order; the host-race finding on an MLX fence word is dropped and every other one keeps `hostTier`. |
| `Hazard/HazardConflict.lean` | `conflict_definite`, `stepT_eq`, `scan_eq` | A DEFINITE conflict between two access sets (`hazardcheck` `conflict`) comes from two known access sets and names at least one witness byte; each witness backs its direction on those sets (`Byte.backs`, the byte `raceTier` checks again). The scan by mask classes (a table of the 729 combinations of the six access masks) is the per-byte scan over `Byte` records. |
| `Hazard/HazardWalk.lean` | `walk_sound` | A reader the unwritten-read walk (`hazardcheck` `unwritten_walk`) returns comes after no committed operation that may write the buffer. |
| `Hazard/HazardBind.lean` | `mayWrite_false`, `raceMode_zero`, `fence_complete`, `outputs_spec`, `untaint_disjoint`, `cutOf_disjoint` | The binding facts `hazardcheck` reads from the dispatch lines and the AIR answer the weaker way when unknown: a binding read as never written has a line and AIR facts that declare it read-only at every index it is bound at (the may-write edges of the ordering); one read as never accessed is bound only at undeclared or unused indices and is no pointer target; every launch of an MLX fence kernel is one; an output of a custom kernel is a declared, not read-only binding of a launch whose kernel forms no pointers, bound once; a GPU copy made exact keeps only bytes outside every MTLBuffer an unordered dispatch may write, and every such dispatch is known. |
| `Bounds/KernelExtent.lean` | `rows_sound` | An extent of an `mx.fast.metal_kernel` array `hazardcheck` gives a binding ("kernel-arg", which makes the bytes outside it stale for stage B) starts at the binding's offset, is not empty, ends within its MTLBuffer, replaces no extent, and its length is the size every call the launch can come from gave the parameter the kernel's source declares at that index. |
| `Hazard/HazardCaps.lean` | `capTier_strong`, `raceConfirm_confirmed`, `launchConfirm_confirmed` | A DEFINITE or CONFIRMED tier left by the caps comes from a run that read no generated bytes and, for a kind that rests on the ordering, a process without a gap in its events; a race is CONFIRMED only from DEFINITE by a replay that differed from a stable serialised result, and a launch-limit only by a sentinel replay that changed nothing while its control changed something. |
| `Hazard/HazardWhy.lean` | `raceWhy_holds`, `raceWhy_some`, `hostWhy_holds`, `hostWhy_some` | The reason `hazardcheck` gives for a SUSPECT dispatch race or host race is true of the data the tier was decided on, and a SUSPECT pair with a byte that backs a direction, or a SUSPECT exact host conflict, always gets one. |
| `Hazard/CmdOrderFastComplete.lean` | `verdictFast_eq`, `edge_ge`, `fwd_iff`, `bwd_iff`, `keysUnique_of` | A verdict `hazardcheck`'s `verdictFast` returns is `CmdOrder.verdict` (given `trackedOk` and no repeated command buffer or encoder id, both checked before asking): every built edge is one `GE` edge, and a checked search holds exactly the reachable nodes. |
| `Hazard/Ivs.lean` | `wf_empty`, `wf_singleton`, `contains_iff`, `wf_insert`, `mem_insert_iff`, `wf_subtract`, `mem_subtract_iff`, `wf_union`, `mem_union_iff`, `overlaps_iff`, `wf_inter`, `mem_inter_iff`, `wf_ofRuns` | Canonical sorted, disjoint, coalesced half-open byte interval set (`Ivs`) used by `HazardUnwritten`: invariant preservation (`WF`) and exact membership soundness for `contains`, `insert`, `subtract`, `union`, `overlaps`, `inter`, and `ofRuns`. |

### Numerics: error bounds, fuzz, NaN and precision

| File | Theorem | Statement |
|---|---|---|
| `Bounds/ErrorBounds.lean` | `tree_bound`, `sum_python`, `dot_python`, `var_bound`, `std_of_var`, `softmax_bound` | In a round-to-nearest model, a sum in any order is within `(n - 1) u Σ\|x\|` for every `n`; the fuzzer's sum, matmul and variance bounds cover the proved errors (conditions below). |
| `Bounds/FormatBounds.lean` | `add_operand_mag`, `inf_accept`, `dot_any`, `norm2_bound`, `rel_step`, `affine_chunk`, `tree_abs` | The same model's overflow condition (no partial sum overflows while `(1 + (n - 1) u)(1 + w) Σ\|x\| ≤ M`), dot products of any length, the 2-norm, and affine quantized matmul; the fuzzer's overflow masks and its sum, mean, cumsum, matmul, conv, norm and quantized-matmul bounds follow them. |
| `Bounds/KernelBounds.lean` | `ev_scale`, `rs_sound`, `rescaled_bound`, `rescaled_range`, `add_ge`, `softmax_rescaled`, `rsqrt_rel`, `mul_err`, `addmm_bound` | Sums of exponentials rescaled whenever the running maximum grows (MLX's looped softmax / logsumexp), inverse square roots (RMS and layer norm) and `alpha A B + beta C`; the fuzzer's softmax, log_softmax, logsumexp, rms_norm, layer_norm and addmm bounds follow them. |
| `Bounds/FuzzSound.lean` | `sumBound_sound`, `meanBound_sound`, `ovfBound_sound`, `ovfBound_fma_sound`, `dotBound_sound`, `maskedBound_sound`, `qmmBound_sound`, `addmmBound_sound`, `norm2Rel_sound`, `rsqrtRel_sound`, `varBound_sound`, `varOvf_sound`, `rescaled_sound`, `softmax_crude`, `softmaxBound_sound` | The theorems above restated with the definitions of `Bounds/Fuzz.lean` as their bounds; `airlean/fuzz/bounds_gen.py`, generated from those definitions, computes every tolerance and overflow mask the fuzzer's sum, mean, cumsum, scatter-add, matmul, conv, quantized-matmul, addmm, norm, variance and softmax checks use. |
| `Bounds/Chain.lean` | `rmsG_sound`, `rmsBound_sound`, `lnG_sound`, `lnBound_sound`, `sdpaDs_sound`, `sdpa_weight_rel`, `sdpaChain_sound`, `sdpaBound_sound` | Compositional error bounds for RMSNorm (`Bounds.rmsG`, `Bounds.rmsBound`), LayerNorm (`Bounds.lnG`, `Bounds.lnBound`), and Scaled Dot-Product Attention (`Bounds.sdpaDs`, `sdpaChain_sound`, and conditional `Bounds.sdpaBound` under bounded logits and a non-overflowing softmax denominator). |
| `Fuzz/Num.lean` | `expEncl_sound`, `sqrtCheck_sound`, `tail` | The fuzz check's exact numbers: the rounded-interval run of the exponential series holds every partial sum past some point (hence the limit, `exp x`); a checked square-root enclosure holds the root. |
| `Fuzz/Bounds.lean` | `dotB_sound`, `sumB_sound`, `meanB_sound`, `addmmB_sound` | The bounds the fuzz check holds a GPU element to are those of `FormatBounds.dot_any`, `ErrorBounds.sum_python`, `ErrorBounds.mean_bound` (accumulator the output type) and `KernelBounds.addmm_bound`, as functions of `K`, `u` and `Σ\|a b\|`. |
| `Fuzz/Flush.lean` | `treeU`, `totalU`, `gUp_ge`, `dotU_sound`, `sumU_sound`, `meanU_sound` | With underflow (each rounding relative or off by at most `η`, the flush threshold or the subnormal spacing), any evaluation order of `n` terms is within `(n - 1) u P + (n - 1) η (1 + 2u)^(n - 1)` of the leaves; the fuzz check's dot (`mm`), sum and mean bounds plus `Check.flushB` hold, with terms a flushing format drops counted whole. |
| `Fuzz/Check.lean` | `judge_num_sound`, `logCheck_sound` | A fuzz element `fuzzcheck` confirms is farther than the bound from every exact value of every accepted input variant; a log enclosure it accepts is bracketed by checked exponential enclosures. |
| `Fuzz/ValueMove.lean` | `decideExact_confirmed_ne`, `decideIntList_confirmed_not_mem` | Generic exact deciders for value-movement, indexing, shape, comparison, uint, in-place, search, and order ops: any `confirmed` GPU value disagrees with every accepted exact variant (including FTZ subnormal variants on flushing formats). |
| `Fuzz/SpecialVal.lean` | `special_confirmed_ne` | Documented IEEE 754-2019 and per-library NaN/Inf conventions for `fuzzcheck` (`--oracle special`): confirms only violations of documented rules and leaves undocumented or library-varying edge cases `unchecked`. |
| `Fuzz/Series.lean` | `gtail`, `gRun_sound`, `gEncl_sound`, `trOk_sound`, `trEncl_sound` | A series whose term ratios stay at most `1/2` in magnitude from some index on has its tail bounded by twice the next term; the rounded-interval run holds every partial sum past some point, hence the limit; the Taylor series of `sin`, `cos`, `sinh`, `cosh` qualify. |
| `Fuzz/Special.lean` | `gincOk_sound`, `gincS_sound` | The series of the regularized incomplete gamma function, `Σ x^k / ((a+1)···(a+k))`, is enclosed once `2x ≤ a + k + 1`. |
| `Fuzz/More.lean` | `em1Ok_sound`, `em1S_sound` | The `expm1` Taylor series is soundly enclosed by `gEncl_sound` once `em1Ok` holds. |
| `Fuzz/OpsExt.lean` | `ivPlus_mem`, `ivNeg_mem`, `ivCmul_mem`, `ivSub_mem`, `ivInv_mem`, `ivDiv_mem`, `asinCheck_sound`, `acosCheck_sound`, `atanCheck_sound`, `asinhCheck_sound`, `acoshCheck_sound`, `atanhCheck_sound`, `roundEven_near`, `evalDagNodeRaw_alg_mem` | Soundness of interval arithmetic (`+`, `-`, `*`, `/`), certified inverse-monotone checks (`arcsin`, `arccos`, `arctan`, `arcsinh`, `arccosh`, `arctanh`), half-to-even rational rounding, and exact-arithmetic algebraic/order DAG step enclosures (`kDag`) for extended `fuzzcheck` ops. |
| `Nan/Ieee.lean` | `add_fin0`, `sub_fin0`, `mul_fin0`, `fma_fin0`, `roundTo_fin0`, `ofInt_fin0`, `div_nan`, `div_inf`, `rem_nan`, `sqrt_nan`, `pack_nan`, `unpack_pack` | In the IEEE specification (`Sem/FloatSpec.lean`), `+`, `-`, `*`, fused multiply-add, narrowing and integer conversion of zero or finite operands give a zero or finite value (an infinity only when `pack` overflows the exponent); a NaN quotient is `0/0`, an infinite quotient has a zero divisor, `frem` is NaN only for a zero divisor, a square root only of a negative value; `pack` writes NaN bits only for NaN. |
| `Nan/Birth.lean` | `lane_cls`, `birth_impossible`, `birth_cause`, `birthExt_core_agrees`, `birthExt_core_none_iff`, `birthExt_impossible`, `birthExt_convert_int_impossible`, `birthExt_cause`, `birthExt_domain_cause` | `nancheck` classifies an interpreter value as `FloatSpec.unpack` does; when `birth` or `birthExt` refuses a NaN made at an instruction from finite operands (including FTZ-tagged variants, `air.divide`, `fdiv fast`, `air.rsqrt`, and `air.convert`), no IEEE execution on the values the operands stand for (flushed or not) has NaN bits; a cause it names holds of every IEEE execution showing the result, and transcendental/fast-math domain causes (`log`, `exp`, `fdivFast`, `domainOp`) match their operand predicates. |
| `Nan/ShadowRun.lean` | `unstableBranchLane_exact_false`, `nearOvf_iff` | Non-tier-changing precursor diagnostic tags for shadow-precision runs: exact operands with no shadow divergence never trigger `"unstable-branch"`, and `"overflow-precursor"` near-max checks characterize `|q| ≥ 2^(emaxOf kd)`. |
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
| `Overflow/KnownBits.lean` | `sound_top`, `sound_const`, `sound_not`, `sound_and`, `sound_or`, `sound_xor`, `sound_shl`, `sound_lshr`, `sound_add`, `sound_zext`, `sound_trunc`, `sound_join_left`, `sound_join_right`, `sound_uMin`, `sound_uMax`, `sound_isConst`, `sound_ofRange` | Pure-Lean `KnownBits` abstract domain (`zeroMask`/`oneMask`, `Sound` invariant) with kernel-checked soundness for all bitwise, shift, O(1) ripple-carry addition, extension/truncation, join, and unsigned interval lifting/projection transfers, wired into `Overflow.Check.aav`. |

### Bit-vector validity and prove mode

| File | Theorem | Statement |
|---|---|---|
| `Symb/Encode.lean` | `holds_of_verify`, `holds_of_check`, `holds_of_unsat`, `Node.constraint_ok` | If Lean's LRAT checker accepts a proof for the CNF of the encoding of a bit-vector formula (`Symb/Formula.lean`, SMT-LIB semantics), the formula's goal holds for every value of its inputs. |
| `Symb/Simp.lean`, `Symb/Poly.lean` | `holds_of_check_simp`, `holds_of_unsat_simp`, `holds_of_simp_imm`, `Node.rule_ok`, `SState.rewriteNode_ok`, `SState.tileRule_ok`, `SState.polyRep_ok`, `Poly.eval_norm`, `Prog.simpProg_wf`, `Prog.holds_of_simpProg` | The same for the encoding after word-level simplification (constant folding, local identities, bit-slice and power-of-2 division/remainder rewrites, tiling recombination, merging equal nodes, ring normal forms of `add`/`sub`/`mul`/`neg`, and direct `.imm 1` short-circuiting): what `symbcheck` and `proveCheck` check. |
| `Symb/Solve.lean` | `Prog.prune_wf`, `Prog.holds_of_prune`, `Prog.optProg_sound`, `Prog.holds_of_opt_imm`, `Prog.holds_of_check_opt` | Cone-of-influence pruning and `simp → prune → withDivFacts → simp` pipeline soundness for `Symb.solve` (`symbcheck` and Stage C). |
| `Symb/Narrow.lean` | `narrow_add`, `narrow_mul`, `narrow_shl`, `narrow_udiv`, `narrow_urem`, `narrow_ult`, `narrow_ule`, `narrow_eq`, `ult_of_lt_pow`, `udiv_twoPow`, `urem_twoPow`, `narrow_and`, `narrow_or`, `narrow_xor`, `narrow_lshr`, `narrow_sub`, `narrow_slt`, `narrow_sle` | An operation on values below `2^a` and `2^b` computed at the width its result needs (`a + b` bits for a product, `max a b + 1` for a sum, ...) and zero-extended has the wide operation's value, and division by `2^j` is a shift: the rewrites of stage C's term builder (`bv._narrow`). |
| `Symb/KnownBits.lean` | `Prog.knownBits_sound`, `Prog.holds_of_knownBits` | Forward `KnownBits` analysis over `Symb.Prog` bit-vector formulas: every node's inferred bit mask is sound for every valuation, and a goal whose bit 0 is known `1` holds for all environments without SAT. |
| `Symb/DivFact.lean` | `Prog.holds_of_withDivFacts`, `Prog.holds_of_check_divFacts`, `Prog.addFact_sound`, `Prog.factors_ok`, `ceilDiv_le_of_le`, `mul_lt_of_lt_ceilDiv`, `Prog.addCeilFact_sound`, `Prog.addCeilMulFact_sound` | `x * y / m < y` when `x < m` and `0 < y`, plus ceil-division bounds `(x * y + m - 1) / m ≤ y` (when `x ≤ m`, `0 < m`) and `tg * m < a` (when `tg < (a + m - 1) / m`, `0 < m`), for quotients whose dividend is a product or `a + (m - 1)` no wider than the quotient (wraparound only shrinks the dividend/product): `symbcheck` appends these facts before simplifying, and a checked proof for the program with the facts gives the goal of the original program. |
| `Symb/Enum.lean` | `applyM_eq`, `nodeCol_eq`, `modP_eq`, `toWq_eq` | The search's solver evaluates rows with `Term.lean`'s `apply` (`Node.sem`'s meaning on `Nat`s): its per-node form with the powers of two computed once and no division where the value is already in range, and its loop over a column of rows with the operation known, compute the same values. |
| `Symb/SymEvalProof.lean`, `Symb/SymEvalAux.lean` | `concrete_sound_of_check_opt`, `concrete_sound_of_opt_imm`, `concrete_sound_of_check`, `formula_sound`, `run_ok`, `sstep_ok`, `intOK_concrete`, `fltOK_concrete`, `gepOK_concrete` | If the formula the symbolic evaluator builds from the AIR for one thread (`SymEval.formula`) holds for every value of its inputs (via `Symb.solve`'s `optProg` LRAT check or constant-true short-circuit), that thread, run by `Eval.step` with the interpreter's primitives (including private memory tracked by the `privOK_concrete` invariant), reaches the claimed fault (`oob-read`, `oob-write`, `div-by-zero`, `int-overflow` / `poisonUse`) for every answer of the rest of the launch to its unknown loads and collectives (including symbolic-offset GEP/shared loads & stores, vectors/aggregates, scalar symbolic private `alloca` slots, and helper calls) and every result of its approximate float instructions. |
| `Symb/TabSound.lean` | `sx_eq_toInt`, `toW_eq_ofInt`, `apply_eq_nodeSem`, `tab_mk_sound`, `tab_value_eq_evalTm`, `tabQuery_wf`, `tabQuery_ins_spec`, `tabQuery_eval_iff`, `tabQuery_unsat_of_check_opt`, `tabQuery_unsat_of_opt_imm`, `tabQuery_implies_of_check_opt`, `tabQuery_invalid_model_sound`, `tabQuery_undef_use_sound`, `sval_icmpC_eq_intSpec`, `sval_conc_eq_bitvec`, `amem_cut_cells_spec`, `amem_cut_fills_spec`, `insPath_sound`, `extractVal_sound`, `vec_extract_insert_sound` | Soundness of Stage C's `Tab.query` bit-vector translation and symbolic-execution primitives: `Search.apply` matches `Symb.Node.sem` (`apply_eq_nodeSem`, via `sx_eq_toInt`/`toW_eq_ofInt`); `Tab.mk` and `Tab.value` match `Tab.evalTm`; for any valid topological cone `ConeOK t cs (t.cone cs)`, `Tab.query` yields a well-formed `Symb.Prog` (`tabQuery_wf`) whose evaluation matches `Tab.evalTm` on all constraints (`tabQuery_eval_iff`), so LRAT/constant-true refutation of `Tab.query` proves unsatisfiability (`tabQuery_unsat_of_check_opt`, `tabQuery_unsat_of_opt_imm`), implication (`tabQuery_implies_of_check_opt`), model-based counterexamples (`tabQuery_invalid_model_sound`), and concrete `Eval.step` `undef-use` (`unreachable`) soundness (`tabQuery_undef_use_sound`); plus concrete `SVal.conc`/`SVal.icmpC` bit-vector soundness (`sval_icmpC_eq_intSpec`, `sval_conc_eq_bitvec`), private-memory interval-cutting (`amem_cut_cells_spec`, `amem_cut_fills_spec`), and concrete vector/aggregate `insPath`/`extractVal`/`extractelement`/`insertelement` soundness (`insPath_sound`, `extractVal_sound`, `vec_extract_insert_sound`). |
| `Prove/Rewrite.lean` | `extract_extract`, `extract_zext`, `extract_concat_lo`, `extract_concat_hi`, `concat_extract`, `concat_ite`, `fshl_shifts`, `fshr_shifts` | The term rewrites prove mode applies when it builds a term keep its value: the bytes of a stored value read back are the value, bytes merged under one condition are the merged value, and `llvm.fshl`/`fshr` are two shifts and an or. |
| `Prove/Rewrite.lean` | `add_nsw_of`, `sub_nsw_of`, `add_nuw_of`, `sub_nuw_of`, `add_value`, `sub_value` | Prove mode's `nsw`/`nuw` obligation for `add` and `sub` (the operation one bit wider on extended operands gives the extended result) excludes the overflow, so the `IntSpec` result is the wrapped value, not poison. |
| `Prove/FloatBounds.lean` | `Opq.eval_lt`, `Opq.evalA_lt`, `u64_opq_eq` | Every opaque float/conversion operation (`Opq`) produces bit patterns strictly below `2 ^ o.width` (exact format width `k.bits` for floats, exact target width for `ftoi`/`fsatI`, `2` for comparisons/checks), so `SV.flt k` stores exact `k.bits`-wide terms that round-trip losslessly across memory store/load and `bitcast`. |
| `Prove/FloatBVSem.lean` | `FloatBV.fneg_val`, `FloatBV.fabs_val`, `FloatBV.fcmp_val`, `FloatBV.fminmax_val`, `FloatBV.fsat_val`, `FloatBV.opq_val` | Exact `QF_BV` lowering of bit-level IEEE-754 float operations (`fneg`, `fabs`, `fcmp`, `fmin`/`fmax`, `saturate`) across all 4 `FKind` formats (`half`, `bfloat`, `float`, `double`) and both `ftz` modes matches `Sem.Float` bit-for-bit. |
| `Prove/IntObl.lean` | `mul_value`, `shl_value`, `lshr_value`, `ashr_value`, `udiv_value`, `urem_value`, `sdiv_value`, `srem_value`, `fshl_nodes`, `fshr_nodes`, `minmax_ite`, `clampBits_eq`, `call_fshl`, `call_fshr`, `call_minmax`, `call_fma`, `call_expect`, `call_clamp`, `call_minmax3`, `call_air_abs`, `call_abs_diff`, `call_fltIntr1`, `call_fltIntr2`, `call_fltIntr3`, `call_convert_ff`, `call_convert_if`, `call_convert_fi`, `call_convert_ii`, `call_median3`, `call_rotate`, `call_llvm_abs`, `call_sat_arith`, `call_hadd`, `call_mul_hi`, `call_mad_hi`, `call_norm_fc` | Prove mode's other integer obligations (no overflow of the wider product, shift amount below the width, exact shifts and divisions, nonzero divisor, no `INT_MIN / -1`) make the `IntSpec` result the value of the node it builds; the interpreter's `fshl`/`fshr`/min-max/`fma`/`expect`/`clamp`/`minmax3`/`air.abs`/`abs_diff`/`median3`/`rotate`/`llvm.abs`/saturating add-sub/`hadd`/`rhadd`/`mul_hi`/`mad_hi`/`normalize_function_constant_predicate`, `air.convert[.sat].*`, and exact scalar float intrinsics are the nodes it builds. |
| `Prove/GroupLink.lean` | `Steps.trans`, `footprint_of_halt`, `load_run`, `store_run`, `next_step`, `next_load`, `next_store`, `next_barrier`, `next_done`, `go_lifetime`, `go_mem_zero`, `go_memset`, `go_memcpy_ss`, `go_memcpy_ps`, `go_memcpy_sp`, `go_coll_barrier`, `go_coll_simd`, `go_matLoad`, `go_matStore`, `answer_ok`, `dec_int`, `enc_int`, `dec_flt`, `enc_flt` | The interpreter's threads in the threadgroup model: solo runs with footprints, a load or store as its byte steps, `GroupEval.next` one evaluator step at a time (including `llvm.lifetime.*` on shared pointers via `go_lifetime`, zero-length `memset`/`memcpy`/`memmove` via `go_mem_zero`, shared/mixed `memset`/`memcpy`/`memmove`, `simdgroup_barrier` / SIMD-group collectives via `go_coll_barrier` and `go_coll_simd`, and `simdgroup_matrix_8x8` loads/stores via `go_matLoad` and `go_matStore`), the codec on scalars as little-endian numbers. |
| `Prove/PrivSem.lean` | `priv_alloc_ok`, `priv_free_fold_ok`, `priv_lifetime_ok`, `ptrAddr_ok`, `pcmp_of_toAddr`, `priv_load_int`, `priv_load_flt`, `priv_store_int`, `priv_store_flt`, `priv_memset_ok`, `priv_memcpy_ok`, `priv_loadBytes_ok`, `priv_storeBytes_ok` | Thread-private `alloca` memory (`SPriv` vs `Concrete.Priv`): allocation, frame cleanup on return, private `llvm.lifetime.{start,end}` (for non-negative offset on `lifetime.start`, using `startLife` in-range and `setLive` otherwise), pointer address comparison (`ptrAddr`/`Concrete.pcmp`), scalar private loads/stores, private `memset`/`memcpy`, and byte-array encoding/decoding across private and shared memory. |
| `Prove/CodecSem.lean` | `codecSize_ok`, `decodeBytes_ok_codec`, `encodeBytes_ok_codec` | Composite vector (`<N x T>`, including packed `<N x i1>`) and aggregate (struct/array) byte encoding and decoding in `Prove/Codec.lean` match `Sem.Layout.decode` and `Sem.Layout.encode` (`Concrete.codec`). |
| `Prove/SimdSem.lean` | `symCombine_ok`, `symCombine_sync`, `symMmaAll_ok` | Symbolic SIMD-group and quad-group collectives (`Prove/Simd.lean`: `simdgroup_barrier`, integer/float/vector reductions and prefix scans, votes/ballot/active-threads mask, `is_first`, broadcasts, shuffles, rotates, fill ops, and `simdgroup_matrix_8x8` multiply-accumulate `symMmaAll`) match `Sem.Group.collAll` (`Sem/Combine.lean`) on every active lane with `inactive = false` and `approx = false`. |
| `Prove/Prune.lean` | `prune_sound`, `prune_wf` | The formula prove mode checks (the goal's cone of the DAG, `var` nodes plain unknowns) is well formed, and its validity gives the goal under every consistent valuation of the DAG. |
| `Prove/DagSem.lean` | `evalV_cons`, `evalV_sub`, `node_val`, `bin_val`, `extract_val`, `concat_val`, `ite_val`, `all_val`, `eq_val`, `eqImm_val`, `addImm_val`, `opaque_val`, `inputByte_val`, `outByte_val` | Every term-builder step of prove mode extends the DAG and gives the value of its operation (rewrites, constant folding, hash-consing and an equality with a constant taken at a narrower width included), under the node values `Dag.evalV` gives for the bytes before and after the launch. |
| `Prove/ExecSemCore.lean`, `Prove/ExecSemOps.lean`, `Prove/ExecSemExt.lean`, `Prove/ExecSem.lean` | `step_sim` | Single-step simulation against `Sem.Eval.step` (split into core definitions/codec, scalar/vector ops/memory/calls, external intrinsics/`simdgroup_matrix`, and top-level control-flow/collective dispatch for faster parallel builds): when prove mode's step succeeds and its obligations hold, the interpreter's step on a thread its symbolic thread stands for goes to the same place with registers, call stack and private memory that agree (including vectors/aggregates, `extractelement`/`insertelement`/`shufflevector`/`extractvalue`/`insertvalue`, `alloca`, helper calls/returns, pointer `icmp`, symbolic `switch`, `memset`/`memcpy`/`memmove`, and shared-memory requests, SIMD-group collectives, barriers or returns). |
| `Prove/RunSemCore.lean`, `Prove/RunSemMem.lean`, `Prove/RunSemMerge.lean`, `Prove/RunSem.lean` | `thread_sim`, `exploreUntil_sim`, `exploreUntil_noJoin`, `gatherSel_ok`, `gatherReads_ok`, `selOf_ok`, `scatterStore_ok`, `ex_scatter`, `cond_fold_ok`, `exploreSwitch_sim`, `privScatterStore_ok`, `mergePriv_ok`, `mergeStack_ok`, `ex_matLoad`, `ex_matStore` | One thread's sub-round between synchronisation points (split into core/control-flow/loads, scatter/private/bulk/`simdgroup_matrix`, path-merge/join, and top-level exploration/thread simulation for parallel builds): `exploreUntil` (with local acyclic diamond IPDOM path merging and per-`(fn, pc)` bounded loop unrolling) and `explore` (`stop = none`, never emitting `.join`) simulate the model thread's solo run (scalar and vector/aggregate loads, symbolic-offset gathers with per-byte read guards `rcond` via `gatherReads_ok`, constant stores, symbolic-offset scatter stores, `simdgroup_matrix_8x8` loads/stores via `ex_matLoad`/`ex_matStore`, private loads/stores, `memset`/`memcpy`/`memmove`, and symbolic `switch` forks), and the merged registers (including `.vec`/`.agg`), call stack, private memory, collective operands, bytes, read/write guards (`rcond`/`wcond`) and footprints are that path's; a gather's or scatter's per-element tests (`y = j - k` at the index's width, with wrap guard `j - k < 2 ^ aw`) hold uniquely for the element its offset accesses. |
| `Prove/RunSemVal.lean` | `indexOf_val`, `scaledOf_val`, `gatherBytes_ok` | A computed offset `indexOf` reads as `(k + ext(y)) * n` has that value; multi-byte `gatherBytes` selects the matching candidate's byte array. |
| `Prove/GroupSem.lean` | `runGroup_sim`, `runGroup_blocks`, `raceCheck_ok`, `fp_addM_ok`, `symStart_ok`, `steps_to_xstar`, `combineTSum_ok`, `groupCollSpec_ok`, `fireCollGroup_ok`, `fireCollGroups_ok`, `runSubRound_sim`, `runEpochLoop_sim` | The symbolic threadgroup run is an instrumented phased run `Phases.Run` (resolving SIMD-group collective rounds per SIMD group inside each barrier interval, accumulating per-thread read/write footprints with symbolic `rcond`/`wcond` guards across sub-rounds so `raceCheck` enforces `Phases.RaceFree` over the full barrier interval, every access in bounds), ending with every thread returned and the memory the symbolic final bytes describe; without barriers or collectives it splits into the threadgroups. |
| `Prove/Groups.lean` | `groupsFrom_runs`, `groupThreads_ok`, `memOK_dropTg` | Several threadgroups with barriers, collectives or threadgroup memory, run one after another (each from the device bytes the earlier ones left, its threadgroup memory unwritten), are each a phased run `Phases.Run` from the memory the one before left, every thread returning, the last leaving the memory the symbolic final bytes describe. |
| `Prove/CrossRace.lean` | `crossRaceCheck_disjoint`, `runFp_frame`, `runFp_access_bound`, `order_exec_det`, `grid_det_of_runFp` | `Ctx.crossRaceCheck` emits symbolic per-byte disjointness obligations (`¬(w1 ∧ w2)`, `¬(w1 ∧ r2)`, `¬(r1 ∧ w2)`) over accumulated threadgroup read/write footprints (`rcond`/`wcond`), implying pairwise disjoint device footprints across threadgroups (`crossRaceCheck_disjoint`); `RunFp` satisfies a device-memory frame theorem (`runFp_frame`) and access bound (`runFp_access_bound`), so any permutation of threadgroups (`order_exec_det`) and any concurrent grid interleaving (`grid_det_of_runFp`, via `Grid.grid_seq_det` and `Grid.tg_det`) reach the same final device memory. |
| `Prove/SoundAux.lean` | `checkGoalArg_holds`, `sliced_goals_hold` | Each single or sliced goal checked with `Prog.withDivFacts` + `Prog.cnfS` + LRAT (`checkGoalArg`, `proveOKSlicedCore`) holds under every consistent valuation of the DAG (`Symb.Prog.holds_of_check_divFacts`). |
| `Prove/Sound.lean`, `Prove/SoundAux.lean` | `prove_sound`, `prove_sound_sliced`, `prove_sound_order_indep`, `prove_sound_grid`, `proveOKSym_of_parts`, `proveOKSliced_of_parts`, `symGoal_spec` | Prove mode partial-correctness soundness (in the Lean model): when `proveCheck` answers PROVED (monolithic `proveOKSym` or parallel per-goal sliced `proveOKSliced`, checked once per slice via `proveHeaderOK` + `checkGoalArg`), on every input with the launch's fixed bytes that meets the `require`s, every complete execution of every threadgroup under any threadgroup permutation (`prove_sound_order_indep`) and any concurrent grid interleaving (`prove_sound_grid`, via `Grid.grid_seq_det`) has every thread return and meets the `ensure` postconditions (`Ensures s m0 ...`) (assuming halting executions exist; termination is not proved, and `prove_sound_grid` assumes non-empty threadgroups `hpos`). |
| `Prove/Equiv.lean`, `Prove/EquivSound.lean` | `proveEquiv_sound`, `proveEquiv_sound_sliced` | Relational two-kernel partial-correctness equivalence (`airlean prove --equiv`): when `proveEquivOKSym` (or per-goal sliced `proveEquivOKSliced`) accepts two kernels under a shared launch/input/precondition specification with matching device-vs-threadgroup classification (`c1.isTg l = false → c2.isTg l = false`), on every input meeting both fixed-byte constraints and the `require`s (assuming halting executions `hrun1`, `hrun2` exist), every sequential index-order threadgroup-by-threadgroup execution of kernel 1 and kernel 2 has an in-bounds phased run for each threadgroup, has every halting threadgroup execution return cleanly, and produces byte-for-byte identical final device memory (`c1.isTg l = false`). |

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
([developer.md#leandiff](developer.md#differential-tests-of-the-lean-evaluator)), and the Lean scheduler is proved to produce executions of the model
for clean runs (`Sem/GroupSpec.lean`, `Group.loop_run` / `GroupSpec.loop_run`).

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
   (`tests/sem/test_sem_sync.py`).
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
5. Benign-race labels (`Model/BenignRaces.lean`; triage dismisses benign races, so a wrong label is a
   missed bug), each pinned by a test in `tests/sem/test_regression_fp.py`:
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
- **A-CMD** (`CmdOrder.SpecE`, `M4Ord`): Metal orders GPU commands only through the constructs
  listed there: Metal 3 fences at encoder boundaries, events, tracked resources within a queue in
  queue order, host synchronisation followed by a commit or `setSignaledValue:`, serial encoders
  except between commands of one indirect-command-buffer execute call (`InCall`, measured by
  `hazards.ordering_icb`), buffer-covering barriers and texture-scoped barriers
  (`MTLBarrierScopeTextures`), and stage-/position-/visibility-exact Metal 4 barriers and fences
  (using queue order `CBInfo.queued`). A fence also orders by queue order (an update in a command
  buffer enqueued or committed before the waiting one's). The values set on an event or MLX fence
  word rise over time, so a wait is released by the least value at or above the one it waits for.
- **A-OBS, A-REPORT, A-RETAIN, A-RES, A-ACCESS** (`Api/ApiRules.lean`): the program learns that GPU
  work finished only through completions, event values and memory that kernels write for it;
  Metal reports a completion only once the status is Completed, in queue order; a retained
  command buffer keeps its buffers alive, and purging may wait for the GPU; every residency call
  has a selector with one of the residency words of `Api/ApiRules.lean`; a kernel reads or writes an
  argument its AIR declares and does not mark unused (`Api/ApiRules.lean`, [findings.md](findings.md#metal-api-findings-airleanhazardapicheckpy-preview)).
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
- Atomics and barrier progress are covered only as modelled in `Model/Atomics.lean` and
  `Model/Barriers.lean`; infinite executions of the data-race model are outside it.
- In the model, a collective inside a branch with inactive-but-unfinished lanes gets stuck.
- That the stage B run produces executions of these models is stated by the conditions above,
  proved for the Lean scheduler's clean runs (`Group.loop_run` / `GroupSpec.loop_run`) and otherwise tested
  (differential tests against the reference interpreter, bit-exact comparisons with the GPU in
  `tests/sem/test_sem_gpu.py`).

## Per-finding trust records

Per-finding trust records (`details.trust`, naming the Lean decider, proved theorems, and
assumptions a CONFIRMED/DEFINITE finding rests on) are emitted by `verdictcheck`
(`Verdict/Trust.lean`), attached by `airlean/engine/findings.py` (`guard_tiers`), and embedded in
certificates; `airlean verify` (`Rec/DeciderCert.lean`) re-verifies certificates for `fuzzcheck`,
`observed`, `apicheck`, `hazardcheck`, and `overflowcheck` in addition to stage-B and launch-limit
certificates.

## Not done

A finding that depends on one of these items is SUSPECT for now ("SUSPECT by design", second
table).

- **Monitor and finder pieces still tested only (not proved):** executable root/may-write tables
  (`taintDescs`, `taintRoots`, `FnInfo.regionWrites`), calls and frames, end-to-end replay
  correspondence for `Sem/RaceDet.lean` across full schedules, and end-to-end induction over
  `mstep`. *(Already proved in `Sem/ShadowSound.lean`, `Sem/MemShadowSound.lean`,
  `Sem/MemShadowOverlaySound.lean`, `Sem/RaceDetSound.lean`, `Sem/FinderSoundFnext.lean`,
  `Sem/FinderSound.lean`, `Sem/FinderSoundSh.lean`, `Sem/Tensor.lean`, and `Sem/EvalModel.lean`:
  vector, aggregate, `mfast`, flat and overlay (`ov = some _`) `MemSh` plus `EvalDriver.commitPar`
  shadow materialization, `loadSh` / uniform-tile `storeSh` / tainted-or-sincos `callWrites`,
  `CollSh`, `partOp`/`partVal` for `ashr`, direct-mode and parallel-TG log-mode (`log = some _`)
  access sets, `RaceDet` vector-clock HB monotonicity / benign-race bridge to `Model/BenignRaces.lean`
  / conflict classification, `flush`/`finalize`/`barrierCheck`, `fnext`, `Tensor` parametricity,
  `runTgStep`/`runTg`, and single-function `Eval` simulation.)*
- **Results of searches no decider checks:** the stage B report of a launch, which the coverage
  block counts, and the evaluator's values the NaN and precision searches report (`Nan/Run.lean`).
  By contrast, `hazard-sem` certificates (routed in `lean/Cmd/AirCheck.lean`) and the finding kinds
  `race-relaxed-flag`, `race-texture`, `simdgroup-barrier-divergence`, `non-resident`, and
  `infinite-loop` (`Check/Replay.lean`) are all replayed by `airlean-check`.
- **Approximate values:** bit-exact evaluation of non-tabled precise fp32 transcendentals (`exp`, `log`, `sin`, `cos`, `tan`, `tanh`, `pow`, `asinh`, `acosh`, `atanh`, `sinpi`, `cospi`, `tanpi`: no table model fits them; `Sem/SpecUlp.lean` encloses all 21 unary and 3 binary MSL transcendentals — including precise `asinh`/`acosh`/`atanh`/`sinpi`/`cospi`/`tanpi` on safe domains and their `half` variants — in conservative ULP intervals for ordered comparisons and integer conversions, while straddling intervals stay approximate), the replay's coarse conversion to half or bfloat, and fast fp32 division without `--rcp` or on an unverified / non-FTZ hardware profile (`airlean-check --rcp` now replays computed-divisor index-path fast fp32 divisions using the verified GPU reciprocal table).
- **Metal 4 tensor operations:** `tensor-op` (covering `matmul2d`, `convolution2d`,
  `tensor-op-scope`, `tensor-op-uniform`, tensor `slice`, element pointers, and tensor
  load/store intrinsics across signed/unsigned `i8`/`i16`/`i32`/`i64` index types and
  `global`/`local`/`constant`/`private` address spaces) has graduated out of `--preview` and is
  replayed by `airlean-check` via `Sem/Tensor.lean` (`oob-tensor` is likewise out of `--preview`);
  value-dependent faults past unmeasured cooperative layouts, NAX cooperative layouts, or
  non-exact type combinations stay conservatively "cannot check" / `SUSPECT` (`Sem/Tensor.lean`,
  [apple-gpu.md](apple-gpu.md#7-metal-4-tensor-ops-matmul2d-convolution2d-cooperative_tensor)).
- **Fences and ordered atomics** in the race judge: `Check/SyncRace.lean` (`judgeSync_sound`) now decides unordered races beside fences and ordered atomics (thread, threadgroup, and device scopes; `acquire`/`release`/`acq_rel`/`seq_cst`) across all valid `rf`; incomplete runs (stopped/parked threadgroups or tainted branches before a fence), truncated sync traces, and hardware-unobserved `mem_flags` mismatches remain conservatively "cannot check".
- **Stage C:** `Symb/TabSound.lean` proves `Tab.query`'s translation (`tabQuery_eval_iff`,
  `tabQuery_unsat_of_check_opt`, `tabQuery_implies_of_check_opt`, `tabQuery_undef_use_sound`) under
  a valid topological cone (`ConeOK t cs (t.cone cs)`), plus concrete `SVal.conc`/`icmpC`,
  `AMem.cut`, and concrete vector/aggregate `insPath`/`extractVal`/`extractelement`/`insertelement`
  soundness. What remains unproved for the `Tab.query` fallback path (`undef-use` claims and unknown
  values in private memory or vectors) is proving `ConeOK` for `Tab.cone`'s `while`+`qsort` loop,
  the `partial def` term builders (`bin`/`notT`/`narrow`), and full symbolic path exploration in
  `Symb/Exec.lean` (`int-overflow` claims are handled by `checkAir`).
- **Indirect command buffers and visible functions** where the recording lacks the data: an
  unlinked external function pointer the recorder did not record, or a visible function table the
  recorder could not describe or that changed after the launch was encoded (`table-changed`).
  *(Runtime `select`/`phi` of linked `[[visible]]` function pointers, dynamic table indexing, and
  concrete out-of-bounds or unset table slots are evaluated by `leaneval` and replayed by
  `airlean-check`, conservatively downgrading tainted or approximate selectors and indices to
  SUSPECT.)*
- **Links from the Lean scheduler** (`Sem/GroupSpec.lean`) to `Model/Atomics.lean` (`GroupSafe` accepts the `AtomicOK` class
  only at bytes a clean run does not touch), `Model/SimdPhases.lean` (the weaker SIMD-phase race
  check) and `Model/Grid.lean` (across threadgroups).
- **Links from the code to the models.** The measured-footprint bridge of `Model/Grid.lean` and the
  AIR-CFG-to-`Simd.Prog` correspondence are not mechanised. `Taint/TaintNI.lean` is not compiled into
  a checker: the Lean monitor on `Taint/TaintNIFull.lean`'s model decides instead (`Sem/Monitor.lean`). The executable links are the differential tests in `tests/lean/test_lean_*.py` and
  `accesscheck` (`tests/leancheck.py`); otherwise the link is by name:
  `tests/lean/test_lean.py::test_python_names_cited_by_the_proofs_exist` fails when a Python
  function, field or path cited by Lean proof comments is gone, and
  `tests/lean/test_lean.py::test_theorems_named_in_docs_are_proved` checks every single-file row of
  the theorem tables above.

## Axioms

To check that the proofs use nothing beyond Lean's kernel and the three standard axioms:

```bash
python3 scripts/lean_forbidden.py lean   # no sorry, admit, native_decide, axiom, ... in any file
cd lean && lake build && lake env lean AxiomAudit.lean
```

`scripts/lean_forbidden.py` scans every Lean file (comments and string literals — preserving
interpolated string `{...}` expressions — removed, plus `lean/lakefile.toml` for forbidden flags)
for `sorry`, `sorryAx`, `mkSorry`, `byAsSorry`, `admit`, `admitGoal`, `native_decide`,
`ofReduceBool`, `ofReduceNat`, `trustCompiler`, `skipKernelTC`, an `axiom` / `axiomDecl`
declaration, `addDecl`, `addAndCompile`, `addDeclWithoutChecking`, `bv_decide`, `csimp`,
`implemented_by`, `extern`, `unsafe`, and `debug.*` options; `tests/lean/test_lean_forbidden.py`
runs the same scan in the fast suite.

`lean/AxiomAudit.lean` checks the theorems themselves. It checks that every theorem in its
representative `#audit_axioms` list exists (and `tests/lean/test_lean.py::test_axiom_audit_theorems_and_modules_are_in_docs`
checks that every listed theorem and library module appears in this page), and its second pass
audits **every** safe (non-`unsafe`) constant of the library (all `AIRLean` and `AIRLean.*` modules
— tens of thousands of constants, including theorems from the tables above that are not
individually repeated in `#audit_axioms`) to ensure none depends on any axiom beyond `propext`,
`Classical.choice`, and `Quot.sound` (while `scripts/lean_forbidden.py` forbids `unsafe` across all
Lean files); on success it prints a line starting with `axiom audit:`. CI runs
`lake env lean AxiomAudit.lean` after the build alongside `leanchecker` and
`scripts/lean_interp_crosscheck.py` (`.github/workflows/lean.yml`), and `tests/lean/test_lean.py::test_axiom_audit`
runs `lake env lean AxiomAudit.lean` in the fast suite (`scripts/preflight.sh` runs it directly and
deselects the duplicate pytest). Add each new headline theorem to the `#audit_axioms` list
at the end of `lean/AxiomAudit.lean`.

## Support modules

Additional driver, parser, and support modules under `lean/AIRLean/` that feed the deciders and theorem tables above:

- **`Check/`**: `Check/Machine.lean`
- **`Coverage/`**: `Coverage/Rules.lean`, `Coverage/Support.lean`
- **`IR/`**: `IR/DataDep.lean`, `IR/Diverge.lean`, `IR/Dump.lean`, `IR/FromJson.lean`, `IR/Lex.lean`, `IR/ParseJson.lean`, `IR/Print.lean`, `IR/Syntax.lean`
- **`Nan/`**: `Nan/BirthRun.lean`, `Nan/Count.lean`
- **`Overflow/`**: `Overflow/Analyze.lean`, `Overflow/Lower.lean`, `Overflow/Model.lean`, `Overflow/Solve.lean`, `Overflow/Term.lean`
- **`Prove/`**: `Prove/Dag.lean`, `Prove/Exec.lean`, `Prove/ExecSemAux.lean`, `Prove/FloatBV.lean`, `Prove/Goal.lean`, `Prove/Launch.lean`, `Prove/Run.lean`, `Prove/RunSemAux.lean`, `Prove/Spec.lean`
- **`Rec/`**: `Rec/Api.lean`, `Rec/Case.lean`, `Rec/Codec.lean`, `Rec/File.lean`, `Rec/Inflate.lean`, `Rec/Launches.lean`, `Rec/Metallib.lean`, `Rec/Observe.lean`, `Rec/Signature.lean`, `Rec/Trace.lean`, `Rec/Views.lean`
- **`Sem/`**: `Sem/ApproxRules.lean`, `Sem/CollSh.lean`, `Sem/DiffExec.lean`, `Sem/Events.lean`, `Sem/FastDiv.lean`, `Sem/Ops.lean`, `Sem/PerfFacts.lean`, `Sem/PyRandom.lean`, `Sem/Raytracing.lean`, `Sem/Render.lean` (`approxBuiltin_not_exact`: interpolated graphics inputs start non-exact `Lvl.apx`), `Sem/Shadow.lean`, `Sem/Value.lean`, `Sem/WitTrace.lean`
- **`Symb/`**: `Symb/Engine.lean`, `Symb/Exec.lean`, `Symb/Intr.lean`, `Symb/SVal.lean`, `Symb/SymEval.lean`, `Symb/Term.lean`
- **`Verdict/`**: `Verdict/AirInfo.lean`, `Verdict/BarrierLint.lean`, `Verdict/Fixups.lean`, `Verdict/Ggml.lean`, `Verdict/JsonLax.lean`, `Verdict/PatchAccept.lean`, `Verdict/Requests.lean`
- **`Hazard/`**: `Hazard/HazardAir.lean`, `Hazard/HazardAirFile.lean`, `Hazard/HazardBindRead.lean`, `Hazard/HazardUnwritten.lean`
- **`Access/`**: `Access/PerfWrites.lean`
