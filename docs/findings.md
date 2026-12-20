# Finding tiers and false-positive rules

AIRLean's first rule is **no false positives by design** (hardware-measured rules are unlocked per
build via declarative profiles in `airlean/hw/profiles/*.json`, currently Apple M4 Pro / macOS
27.2; verdicts still rest on the trust base: recorder, AIR parser, Lean runtime, and measured
hardware facts). When it cannot be sure that a finding is a bug, it reports it as SUSPECT. This page says
what each tier means, what to do with a finding, which rules decide the tiers, and how to report
a false positive.

- [Tiers](#tiers) and [What to do with a finding](#what-to-do-with-a-finding)
- [Silent undefined behaviour](#silent-undefined-behaviour) and [SUSPECT by design](#suspect-by-design)
- [Tier guards](#tier-guards-airleanenginefindingspy), [Rule ids](#rule-ids), [Preview gate](#preview-gate-findingsgate_preview), and [Rules that prevent false positives](#rules-that-prevent-false-positives)
- Checkers and modes: [Inter-dispatch](#inter-dispatch-findings-airleanhazard), [Metal API](#metal-api-findings-airleanhazardapicheckpy-preview), [Non-termination](#non-termination-preview), [Precision](#precision-analyze---precision-airleanchecksprecisionpy), [Neighbour-fill](#neighbour-fill-confirmation-analyzeconfirm_by_fill), [SUSPECT auto-triage](#suspect-auto-triage---triage)
- Special cases: [Apple code](#apple-code), [Linked and stitched functions](#linked-and-stitched-functions), [Live validation](#live-validation)
- Reporting and verification: [Known-bug labels](#known-bug-labels-findingslabel_known), [Grouping](#grouping), [Witness certificates](#witness-certificates---witness-dir-airlean-verify)
- Numeric oracles: [Fuzzer CONFIRMED conditions](#fuzzer-confirmed-conditions), [Tolerances](#tolerances-of-the-numeric-oracles)
- [False-positive reports](#false-positive-reports) and [Confirming a new finding](#confirming-a-new-finding)

## Tiers

| Tier | Meaning |
|---|---|
| CONFIRMED | The real GPU showed it, under the rule of the producer that reported it ([Tier guards](#tier-guards-airleanenginefindingspy)). Examples: the shader validation layer reported the out-of-bounds access while the replay ran on exactly the inputs of the real run; a kernel without atomics gave different outputs on identical inputs; the GPU's result differs from the exact result of the same AIR; the [fuzzer conditions](#fuzzer-confirmed-conditions) all hold. |
| DEFINITE | Undefined behaviour on the recorded launch with its real inputs: stage B (the Lean evaluator) found a concrete path to it, and no generated (guessed) data takes part in any address, branch condition or divisor on that path. The rule-based checkers (symbolic stage C, inter-dispatch ordering, Metal API rules, the float-CAS lint, the launch check) also report DEFINITE, each under its own rule. |
| SUSPECT | Everything else: the finding depends on generated data, on the schedule, on hardware behaviour that is not guaranteed, or on something AIRLean cannot check. SUSPECT findings are leads, not bugs. |

A finding keeps CONFIRMED or DEFINITE only when a Lean checker decided it ([Tier
guards](#tier-guards-airleanenginefindingspy)); otherwise it is SUSPECT with `details.lean` =
`no checker: <why>`. Some findings stay SUSPECT whatever the evidence: [SUSPECT by
design](#suspect-by-design).

Only CONFIRMED and DEFINITE findings count as bugs: they are printed by default and give exit
status 1 ([usage.md#exit-codes](usage.md#exit-codes); `--fail-on` chooses the tiers). SUSPECT findings are
printed with `--all`.

## What to do with a finding

Every report entry ends with a "what to do" line (`advice` in
[airlean/engine/findings.py](../airlean/engine/findings.py)). For your own kernel, and when the owner is not
known, it is the line for the finding's kind (`ADVICE`; every kind has one). When the owner
label names a library, code a library generated or an Apple framework, it says instead to
upgrade or to report upstream (to Apple for Apple code) and links this section. The kinds whose
advice holds for any owner keep their own line (`internal-invariant`, `gpu-interp-mismatch`,
`unresolved-pointer`, and `dispatch-race`, whose launches the program's own host code may
order). Reports and the `--json` document link this file by its absolute path in the AIRLean
checkout (the repository's copy for an install without `docs/`).

| Tier | What to do |
|---|---|
| CONFIRMED | The GPU showed it. Fix the kernel or its launch and run the same command again: the finding must go away. |
| DEFINITE | Undefined behaviour on the recorded launch with the real inputs. It may show no symptom on this GPU ([Silent undefined behaviour](#silent-undefined-behaviour)); fix it all the same. |
| SUSPECT | Check first that it is real. `--triage` settles stage B's races and out-of-bounds accesses ([SUSPECT auto-triage](#suspect-auto-triage---triage)); for the others the message, `details` and the rules below say why it is SUSPECT. |
| `internal-invariant` | A bug in AIRLean, not in the program ([Tier guards](#tier-guards-airleanenginefindingspy)): report it with the `--json` document. |

The owner label (`[library mlx 0.32.4]`, `[your kernel ...]`, `details.owner`;
[usage.md](usage.md)) says whose code it is. Fix your own kernels. For a library's kernel, or
code a library generated:

1. **Known already?** Check [BUGS.md](../BUGS.md) (the bugs AIRLean found, with their upstream
   links) and the project's issues and pull requests. Re-run on the latest release, and on the
   main branch if you can: it may be fixed there. A finding in a kernel family with a known bug
   carries a `known bug:` line ([Known-bug labels](#known-bug-labels-findingslabel_known)).
2. **Reproduce it through the public API** in a fresh process ([Confirming a new
   finding](#confirming-a-new-finding)): a symptom (wrong values, a neighbouring array
   overwritten, nondeterminism), or say that it is silent.
3. **Follow the project's policy on AI-written reports.** MLX's issue templates ask the
   reporter to confirm that AI did not write the issue; llama.cpp rejects AI-only reports.
   Write the issue yourself. An out-of-bounds write reachable from ordinary API arguments may
   be a security issue: read the project's security policy first.
4. **File the facts and the repro, not the recording.** Library version, kernel, launch (grid,
   threadgroup size, buffer sizes), the finding as printed, the root cause if known, and the
   public-API repro. A recording holds the program's buffer contents.
5. **One issue per root cause.** One report entry is one root cause ([Grouping](#grouping));
   entries in different kernels can still share one, for example a host-side size computation.

## Silent undefined behaviour

The tier says how certain the undefined behaviour is, not whether it is visible. Undefined
behaviour per the Metal specification on the recorded path, with exact data, is DEFINITE even
when the output on this GPU is right: an uninitialised threadgroup read (M4 Pro reads 0, and the
message says so), or threads of one threadgroup waiting at different barriers. A GPU
observation makes a finding CONFIRMED whether or not the output changes: a read past a buffer
that the validation layer reports is CONFIRMED even when the output is correct. Another chip,
OS build or compiler version may turn such a bug into wrong results; note that the bug is
**silent** when reporting it.

One kind of silent undefined behaviour stays SUSPECT: threads that return before a barrier the
rest of their threadgroup executes (`barrier-divergence`). Exited threads do not block a barrier
on Apple GPUs, so the barrier completes there.

## SUSPECT by design

Some findings stay SUSPECT however good the evidence of the run, because neither the hardware
nor the Metal specification promises the outcome the finding would claim, or because a claim
would rest on something AIRLean cannot check. These are not gaps to close. [lean.md](lean.md)
("SUSPECT by design") has the Lean rule behind each.

| Class | Why it stays SUSPECT |
|---|---|
| Apple code (MPS, MPSGraph) | No source and no root cause; the AIR model is not checked against Apple's compiler; a replay cannot tell a fault from a contract of Apple's code. Capped by `pipeline.cap_apple` ([Apple code](#apple-code)) |
| A value from an approximate operation in an address, branch or divisor | The GPU's result is not known bit for bit: fast-math operations, `air.dot`, half division, and every math function without a measured table (precise fp32 `exp`, `log`, `sin`, `cos`, `tan`, `tanh`, `pow`: no table model fits them). The measured tables, the reciprocal table, and `lean/AIRLean/Sem/SpecUlp.lean`'s sound ULP intervals for ordered comparisons and integer conversions make some of them exact ("Approximate values are taint" under [Rules that prevent false positives](#rules-that-prevent-false-positives)) |
| A fault whose address or condition rests on memory read after an out-of-bounds store | The hardware may turn the store into a write to a neighbouring buffer, or to the bytes read later ([apple-gpu.md](apple-gpu.md) 3.1). The witness replay drops the store and makes every later load unknown: a fault reached before the store, or one that rests on no loaded value, is still confirmed |
| A spin-wait released only by a later threadgroup | Metal gives no forward-progress guarantee across threadgroups; with room for one resident threadgroup the flag is never set, and the recording does not say how many fit. Reported as `occupancy-hang`; a finding past such a spin is "cannot check" in the replay. A release by an earlier threadgroup is replayed (up to 1,024 of them) |
| Schedule-dependent values | The value a contended atomic returns, a write/write of identical bytes, conflicts inside one SIMD group, threads returning before a barrier: other schedules give other outcomes, or the GPU completes what the specification calls undefined ([rules below](#rules-that-prevent-false-positives)) |
| Data-only integer overflow, garbage times an exact zero, constant fill operands of inactive lanes | The hardware wraps, or the result does not depend on the garbage ([rules below](#rules-that-prevent-false-positives)) |
| A texture fault; a value read from a texture other than an in-bounds texel of a read-only texture made from a bound buffer | An out-of-range texture access is defined (MSL 2.2), so no texture fault is ever claimed; other texels, `sample` and `gather` are unknown values |
| `precision-loss` | The shadow-precision mode reports leads only |
| A DEFINITE from GPU observations (stage A, stage D, live validation) | An observation can only make a finding CONFIRMED |

Not by design: these are SUSPECT until the missing checker exists ([lean.md](lean.md), "Not
done"):

| Class | Why it is SUSPECT now |
|---|---|
| A stage B finding of a rule `airlean-check` does not replay | Only the rules of `verify.REPLAYED_RULES` are replayed (22 rules covering faults, memory and texture races, barrier and `simdgroup_barrier` divergence, misaligned accesses, inactive-lane/uninit/stale uses, tensor-op scope/uniform checks, `non-resident`, and `infinite-loop`); any other rule ends SUSPECT, with the tier it had in `details.lean_tier` |
| A fault that rests on a fast fp32 division | The witness replay has no reciprocal table, so it keeps the quotient unknown |
| A race in a kernel with fences or ordered (non-relaxed) atomics | The replay judges races beside relaxed atomics only |
| A finding in a launch that writes a texture made from a buffer it reaches | The witness replay does not model the texture's writes to that buffer: "cannot check" |
| A value-dependent `simdgroup_matrix` claim | The witness replay and the taint monitor compute the products only with the measured tables (`--math`); without them (no `airlean setup` on this GPU) a product is unknown |
| A replay past its limits | More than 2,000,000 steps in a thread, calls nested deeper than 256, more than 1,024 earlier threadgroups to release a spin, or exceeding `maxBytes` / `moveCap` / `traceCap` (configurable via `airlean verify --max-*` or `AIRLEAN_REPLAY_MAX_*`): "cannot check (limit: ...)" |

## Tier guards (`airlean/engine/findings.py`)

Every CONFIRMED or DEFINITE finding must carry the evidence that the rule of its producer
(`details["source"]`, `sem` when absent) asks for. The rules are Lean's: `lake exe airlean-bin verdictcheck`
decides them (`lean/AIRLean/Verdict/`, [lean.md](lean.md)); there is no Python
form of them. The guards run where findings merge: `analyze.analyze_dispatches`,
`analyze.run_diffexec`, and the final list of `analyze.run_pipeline` (which also holds the
inter-dispatch findings), so every entry point passes through them. A finding that breaks its
rule is a bug in AIRLean: it becomes SUSPECT `internal-invariant` (the original kind and tier in
`details`, counted in the stats as `internal-invariant`); under pytest it raises
`TierInvariantError`. A producer without a rule cannot report above SUSPECT. Without a built,
current `verdictcheck` (`airlean setup --lean`), or when it fails, the run stops with exit 4.
A finding that passes says `details.verdict = "lean"`, carries a trust record from `verdictcheck`
(`details.trust`), is verified against the per-run Lean seal log (`AIRLEAN_SEAL_LOG`) by
`seal.verify_seals` (exiting 4 if any CONFIRMED or DEFINITE finding lacks a matching seal record),
and on chips without a matching hardware profile in `airlean/hw/profiles/` (`hwGate` / `measuredRules`) is
capped at SUSPECT by `cap_untested` (`details.untested_hardware`, `details.untested_tier`). The
preview gate, the known-bug labels and the tiers of stages A and D are decided by `verdictcheck`
too.

One rule applies before the producer's: a CONFIRMED or DEFINITE finding about Apple code
(`details.apple_code`, or code from a library under `/System/`) breaks the guard. Apple code is
capped at SUSPECT before that (`pipeline.cap_apple`, [Apple code](#apple-code)).

| Producer (`source`) | Kinds and tiers | Evidence checked |
|---|---|---|
| `sem` (stage B) | any kind, DEFINITE | the pipeline is modelled (origin not `(unsupported)`); an out-of-bounds access lies outside its allocation (`offset`, `bytes`, `size`), the allocation is dead, or the rule is `constant-write`; a race has a second, different thread; `non-resident` is never above SUSPECT from this producer (promoted by `api-residency`) |
| `sem`, `symb` | `oob-read` / `oob-write`, CONFIRMED | `inputs_exact`, and a GPU validation replay (`observed` = `gpu-validation`) or a neighbour fill that saw the access (`observed` = `neighbour-fill`, `fill.observed`) |
| `symb` (stage C) | any kind, DEFINITE | stage B's evaluator reports the finding on a witness threadgroup (`witness_tg`, `symb_condition`), and the `sem` rule |
| `lint` | `float-cas-compare`, DEFINITE | the compare-exchange line and the `fcmp` predicate |
| `launch` (`check_launch`) | `launch-limit`, DEFINITE | the recorded grid (`grid`, `tpt`, `kind`) has an axis of 2^32 or more threads on which fewer threadgroups execute than are launched, and `threadgroups_executed` / `threadgroups_launched` are those counts |
| `tensor-op` (preview) | `launch-limit`, DEFINITE; any other kind as `sem` | a Metal 4 `matmul2d` built for `execution_simdgroups<N>` (`scope_simdgroups`) run in threadgroups of another number of SIMD-groups (`launch_simdgroups`), and the `sem` rule. Every other stage B finding of a launch that runs tensor operations has this source too |
| `hazard-launch` | `launch-limit`, DEFINITE / CONFIRMED | threads per threadgroup above `maxTotalThreadsPerThreadgroup` or 1024; CONFIRMED also needs `replay_skipped`. Threadgroup memory (static + dynamic) above 64 KiB: DEFINITE only |
| `hazard` | `dispatch-race`, DEFINITE / CONFIRMED | the relation was observed unordered on M4 in one of the conflict's directions (Lean's `HazardRules.measured`), conflicting bytes, two different operations; CONFIRMED also needs a pair replay that differs from a stable serialised run |
| `hazard-sem` (preview) | `race`, DEFINITE | the `sem` rule; the run did not read generated bytes |
| `hazard-gpu-error` | `gpu-error`, CONFIRMED | a program-caused error code and later GPU work on the failed command buffer's buffers |
| `hazard-host` (preview) | `host-race`, DEFINITE | a CPU read of a byte the GPU writes (`cpu`, `gpu`), with the command buffer in flight at the trap (`status` Committed or Scheduled) |
| `hazard-unwritten` (preview) | `unwritten-read`, DEFINITE | unwritten bytes (`bytes`) and their use (`use`); the reader is another launch than the producer |
| `gpu-validation` (stage A) | `oob-read` / `oob-write`, CONFIRMED | `inputs_exact` and the validation message. SUSPECT instead: a message that names another compute function (a late report of a warm worker's previous replay); a message that may be a late report of an earlier replay of the same kernel and that a fresh process does not repeat; an access reported by GPU address in a kernel that can load pointers from memory; a replay that rewrote a pointer fixup that may be data. The replay rewrites only the fixups stage B applies, so two `uint32` indices that happen to equal a GPU address stay indices |
| `gpu-nondeterminism` (stage A) | `race`, CONFIRMED | `inputs_exact` and the buffers that differed across replays, not counting the stored pointers the replay rewrites; no out-of-bounds access in the validation replay (stray loads and stores also make outputs differ: SUSPECT); no pointer fixups |
| `diffexec` (stage D) | `gpu-interp-mismatch`, CONFIRMED | exact path without caps; or the format signature on every element (at least two on the approximate path) without a blocking cap; or a confirmed merged-load model |
| `diffexec` | `misaligned`, CONFIRMED | `observed` and the rounding of the merged-load model |
| `api-lifetime` (preview) | `use-after-free`, DEFINITE | a free (not a purgeable state) under an unretained command buffer that was committed, had a status below Completed and accesses the buffer (`accessed`); nothing signals and nothing was seen done (`signals`, `seen_later`), unless it was committed after the free (`committed_after_free`) |
| `api-concurrent` (preview) | `api-concurrent-use`, DEFINITE | two different, known thread ids |
| `api-validation` (preview) | the kind of a curated message, DEFINITE | a Metal API-validation message of that kind from `apicheck.VALIDATION` |
| `api-residency` (preview) | `non-resident`, DEFINITE | an exact address (`exact_address`) and complete residency information (`residency_complete`, set by `apicheck.promote_residency`), witness-replayed by `airlean-check` |
| `precision` (preview) | `precision-loss`, SUSPECT only | none: the shadow-precision mode never reports above SUSPECT |
| `live-validation` (preview) | `oob-read` / `oob-write`, CONFIRMED | the first shader-validation report of the second run (`order` 0), in a kernel that is not Apple code, its name standing for one code (`airlean/gpu/live.py`) |
| `non-interference` | `outside-view-read`, CONFIRMED | `inputs_exact`, A/B/A/B outside-view fill stability (`abab_stable`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `layout-replay` | `layout-mismatch`, CONFIRMED | `exact_op`, no NaN/Inf inputs (`specials` false), A/B/A/B stability (`abab_stable`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `build-fail` | `kernel-build-failed`, DEFINITE | non-Apple library (`apple` false) and program exit matching the recorded build error (`matched_exit`) |
| `op-cpu-check` | `numeric`, CONFIRMED | non-Apple code, 3/3 GPU reproduction (`reps` 3), CPU value within Lean bound (`cpu_within`), Lean `fuzzcheck` confirmation (`lean_confirmed`), and fresh-process reproduction (`fresh` = `REPRODUCED`) |
| `kernel-identity` | `kernel-identity-mismatch`, DEFINITE | non-Apple code, eager execution (`lazy` false), unambiguous mark bracket (`ambiguous` false), and exactly one bracketed dispatch (`dispatches_in_call` 1) |

**Which Lean checker decides.** A finding that passes its rule keeps CONFIRMED or DEFINITE only
when a Lean checker decided it (`findings.LEAN`):

- a stage B finding (`sem`, `tensor-op`, `hazard-sem`, or `api-residency`): `airlean-check`
  replayed its witness and confirmed it (`details.lean` = `verified: ...`). It replays all 22
  rules of `verify.REPLAYED_RULES`: faults (`out-of-bounds`, `null-access`, `dead-object`,
  `constant-write`, `div-by-zero`, `sdiv-overflow`, `unreachable`, `poison-use`), races
  (`race-threadgroup`, `race-device`, `race-relaxed-flag`, `race-texture`), barrier divergence
  (`barrier-divergence`, `simdgroup-barrier-divergence`), misaligned accesses, uses of an
  inactive lane's, uninitialised or stale value, Metal 4 tensor-op execution-scope and
  uniform-entry violations (`tensor-op-scope`, `tensor-op-uniform`), `non-resident`, and
  `infinite-loop`. A stage B out-of-bounds access CONFIRMED by a GPU validation replay counts too;
- a stage C finding: `leaneval --symb` / `symbcheck` decided it (`details.symbcheck`);
- an inter-dispatch finding (`hazard`, `hazard-launch`, `hazard-gpu-error`, `hazard-host`,
  `hazard-unwritten`): `hazardcheck` decided its tier (`details.lean` = `hazardcheck`);
- a Metal API finding (`api-lifetime`, `api-concurrent`, `api-validation`): `apicheck` decided it;
- a float-CAS lint, build-fail, or kernel-identity finding (`lint`, `build-fail`,
  `kernel-identity`): `verdictcheck` verified it (`details.lean` = `verified: ...`);
- a launch-limit of the launch check (`launch`): `verdictcheck` recomputes the lost threadgroups
  from the grid;
- a finding CONFIRMED from a GPU observation (`gpu-validation`, `gpu-nondeterminism`, `diffexec`,
  `live-validation`, `non-interference`, `layout-replay`, `op-cpu-check`, plus validation and
  neighbour-fill promotions): `verdictcheck` decided its rule. The 15 observation-based CONFIRMED
  paths in `Observed.lean` (`gpu-error`, `worker-crash`, `metamorphic`, `boundary-rows`,
  `large-stride`, `large-tensor`, `ggml`, `fuzz`, `harness`, `call-order`, `non-interference`,
  `layout-replay`, `random-invariant`, `ggml-exact`, and `fused-dag`) are decided by `verdictcheck` from those
  observations (`airlean/lean/observed.py`).

Finding kinds (`airlean/dispatch.py` `KINDS`) also include `inactive-lane-read`, `int-overflow`,
`nan-introduced`, `output-not-written`, `stack-overflow`, `undef-use`, `uninit-read`,
`gpu-validation`, and `unsupported` (used for unsupported-construct records rather than bug
findings) alongside the kinds listed in the tables above.

Every other CONFIRMED or DEFINITE finding becomes SUSPECT with `details.lean` =
`no checker: <why>` and its old tier in `details.lean_tier` (counted as `lean:no checker`).
That covers single findings a Lean checker did not confirm (for example a stage B finding
`airlean-check` could not replay, a stage C finding without `symbcheck`, or a DEFINITE from an
observation-only producer such as stage A, stage D or live validation). `tests/lean/test_lean_tiers.py`
lists every place in the code that names a CONFIRMED or DEFINITE tier, so a new one fails until
it is classified.

On the known bugs, the full Lean re-check confirmed 68 of the 70 CONFIRMED or DEFINITE
findings again, refuted none, and left the controls clean; the other two are SUSPECT by design
([benchmark.md](benchmark.md#lean-re-check-of-the-known-findings)).

Every DEFINITE of stage B (and of stage C) names the rule it rests on in `details.rule`:
`out-of-bounds`, `race-threadgroup`, `poison-use`, `div-by-zero`, ... The launch checks,
`hazard` and stage D do the same for their DEFINITE and CONFIRMED findings (`grid-axis-wrap`,
`launch-threads`, `launch-tg-memory`, `dispatch-race`, `gpu-error`, `gpu-interp-mismatch`,
`format-signature`, `misaligned-merged-load`); the ids are listed under [Rule ids](#rule-ids).

### Rule ids

The ids and their basis (LLVM LangRef, MSL, an M4 measurement, a Lean theorem) are Lean's
table `ruleIds` ([lean/AIRLean/Verdict/RuleIds.lean](../lean/AIRLean/Verdict/RuleIds.lean),
`verdictcheck` `tables`). `tests/sem/test_finding_rules.py` checks that every id the Lean finder,
stage D and the Python producers can emit is in it (the ids the finder and stage D compute:
`AIRLean.Sem.RuleIdsCited`), and that this table is Lean's:

| Rule id | Basis |
|---|---|
| `out-of-bounds` | LangRef load/store/memcpy: an access outside the object it is based on is UB |
| `null-access` | LangRef: an access through a null or invalid pointer is UB |
| `gep-roundtrip` | LangRef getelementptr inbounds: a pointer outside its object is poison, also when later arithmetic brings it back (SUSPECT only: the access is in bounds) |
| `dead-object` | LangRef llvm.lifetime.end: an access outside the object's lifetime is UB |
| `constant-write` | MSL 4.1 constant address space: writing to read-only constant memory is UB |
| `misaligned` | LangRef load/store: an address below the stated `align` is UB |
| `race-threadgroup` | MSL memory model: conflicting non-atomic accesses of one threadgroup with no barrier in between (race-free epochs are schedule independent: lean/AIRLean/Model/Epoch.lean) |
| `race-device` | MSL memory model: conflicting non-atomic accesses of different threadgroups with no happens-before order (release/acquire atomics or fences) |
| `race-relaxed-flag` | MSL memory model: relaxed atomics do not order plain accesses; weak message passing MEASURED on M4 Pro (docs/apple-gpu.md 2) |
| `race-texture` | MSL memory model: conflicting texture accesses of one threadgroup at the same texel with no mem_texture barrier in between (MSL 6.10.1) |
| `barrier-divergence` | MSL threadgroup_barrier: every thread of the threadgroup must execute the same barrier (lean/AIRLean/Model/Barriers.lean) |
| `simdgroup-barrier-divergence` | MSL simdgroup_barrier: every lane of a SIMD-group must execute the same simdgroup_barrier (MSL 6.10.1) |
| `poison-use` | LangRef poison (nsw/nuw/exact, shift >= width, fptoi out of range, undef): UB as an address, a branch condition or a divisor |
| `uninit-use` | LangRef: uninitialised memory reads as undef; UB as an address, a branch condition or a divisor |
| `inactive-lane-use` | MSL SIMD-group functions: a value read from an inactive lane is undefined; used as an address, a branch condition or a divisor |
| `stale-tensor-use` | a read past the bound tensor's storage (garbage, not the program's data) used as an address, a branch condition, a divisor or a store into a tensor (docs/findings.md, oob-tensor) |
| `div-by-zero` | LangRef udiv/sdiv/urem/srem: a zero divisor is immediate UB |
| `sdiv-overflow` | LangRef sdiv/srem: INT_MIN / -1 is immediate UB |
| `unreachable` | LangRef unreachable: executing it is UB |
| `non-resident` | Metal: a resource a kernel reaches only through a GPU address must be made resident (useResource, useHeap or a residency set) for the pass that uses it |
| `infinite-loop` | the thread's registers repeat at a block entry while the loop reads only memory no thread writes, so it never exits; without side effects such a loop is also UB (LangRef mustprogress) |
| `tensor-op-scope` | MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): UB when the SIMD-groups dispatched do not match the tensor operation's execution_simdgroups<N> |
| `tensor-op-uniform` | MetalPerformancePrimitives (MPPTensorOpsMatMul2d.h): every thread of a tensor operation's execution scope must enter the run |
| `grid-axis-wrap` | MEASURED on M4 Pro: the thread count along a grid axis wraps modulo 2^32 and the other threadgroups never run, with no error (docs/apple-gpu.md 6) |
| `launch-threads` | MEASURED on M4 Pro: a launch with more threads per threadgroup than the pipeline or device allows is skipped silently (docs/apple-gpu.md 6) |
| `launch-tg-memory` | MEASURED on M4 Pro: threadgroup memory past 64 KiB is not kept, with no error (docs/apple-gpu.md 6) |
| `dispatch-race` | Metal command ordering: two GPU operations with no barrier, fence, event, tracked-resource or host order between them; a conflicting byte whose value differs, in a (relation, direction) MEASURED to overlap on M4 Pro (docs/apple-gpu.md 6) |
| `dispatch-race-war-waw` | dispatch-race whose differing bytes are write-after-read or write-after-write only (MEASURED on M4 Pro by eval/research/probes/hazards.py ordering_war / ordering_waw; preview; review target 1.1.0) |
| `host-race` | Metal: the CPU may read a buffer's contents only after the command buffers that write it complete; a DEFINITE read gets a known value that the in-flight dispatch then changes (preview; review target 1.1.0) |
| `unwritten-read` | MLX: mx.fast.metal_kernel outputs are uninitialised without init_value (CustomKernel::eval_gpu allocates them, never from an input); a read of bytes the kernel did not write gets an earlier array's data (LangRef: uninitialised memory reads as undef; preview; review target 1.1.0) |
| `gpu-error` | Metal: the command buffer ended with MTLCommandBufferStatusError and a program-caused error code, and the program then used its buffers |
| `gpu-interp-mismatch` | MEASURED on M4 Pro: the GPU's result, the same in every run, differs from the Lean evaluator (which models M4 Pro float rounding, flush and math tables) on the same AIR with exact inputs |
| `format-signature` | MEASURED on M4 Pro: the stored bits are the other 16-bit float format's encoding of the expected value, as when a float to bfloat conversion stores half bits (docs/apple-gpu.md 4.8) |
| `misaligned-merged-load` | MEASURED on M4 Pro: the GPU output is what merged misaligned loads give (docs/apple-gpu.md 3.4) |

## Preview gate (`findings.gate_preview`)

A new finding kind, a new producer (`details["source"]`) or a new DEFINITE rule
(`details["rule"]`, for example `dispatch-race-war-waw`: dispatch races whose differing bytes
are write-after-read or write-after-write only) starts in preview. It is listed in the preview
table (`previewTable` in `lean/AIRLean/Verdict/Guards.lean`, copied for the tests in
`tests/verdict_tables_ref.py`) with the pre-1.0 development series (`0.1.0`, corresponding to the
untagged `0.1.0b1` line) that added it. Without `--preview` its
CONFIRMED and DEFINITE findings become SUSPECT; the tier they had is kept in
`details.preview_tier`, and every finding of a preview checker has `details.preview` set. The
gate runs on the final list of `analyze.run_pipeline`, so it holds for every entry point. Fuzz
oracles that write their own records apply it themselves when gated.

A checker that only promotes findings is listed by its `details["observed"]`. Without
`--preview` its findings fall back to the tier they had before it (`details.promoted_from`), not
to SUSPECT, unless another part of the finding (producer, kind, rule or path `details["via"]`)
is in preview too.

A checker leaves the preview table after it has shipped in one minor release with no
CONFIRMED or DEFINITE finding, measured with `--preview`, on the controls (the regression
controls and the benchmark's control cases) and on at least one library test suite (`airlean
dev suite analyze`). The release notes say which checkers left preview, since their findings can
newly appear above SUSPECT. Tests: `tests/core/test_findings.py::test_preview_gate`.

In preview now (`special-values` graduated after its rules moved into `fuzzcheck`, and
`boundary-rows` graduated after its rules were verified in `verdictcheck`; the
remaining 15 entries stay gated at `SUSPECT` by default in `1.0.0` until they complete a
`1.x` minor release cycle with no false positives observed on controls and a library suite under
`--preview`):

| Entry | Since | Review target | What |
|---|---|---|---|
| `tensor-op` | 0.1.0 | 1.1.0 | every finding of a launch that runs Metal 4 tensor operations (`matmul2d`, `convolution2d`), with their execution-scope and uniform-entry checks |
| `hazard-sem` | 0.1.0 | 1.1.0 | `race` findings of the inter-dispatch all-threadgroup access-set runs |
| `dispatch-race-war-waw` | 0.1.0 | 1.1.0 | the rule above |
| `neighbour-fill` | 0.1.0 | 1.1.0 | [Neighbour-fill confirmation](#neighbour-fill-confirmation-analyzeconfirm_by_fill) |
| `host-race` | 0.1.0 | 1.1.0 | [Inter-dispatch findings](#inter-dispatch-findings-airleanhazard) |
| `hazard-unwritten` | 0.1.0 | 1.1.0 | the `unwritten-read` check |
| `oob-annotated` | 0.1.0 | 1.1.0 | reads past a byte range the program declared |
| `api-lifetime`, `api-concurrent`, `api-validation` | 0.1.0 | 1.1.0 | [Metal API findings](#metal-api-findings-airleanhazardapicheckpy-preview) |
| `non-resident` | 0.1.0 | 1.1.0 | the residency check |
| `infinite-loop` | 0.1.0 | 1.1.0 | proven non-termination |
| `precision` | 0.1.0 | 1.1.0 | the shadow-precision mode (SUSPECT only in any case) |
| `linked-pipeline` | 0.1.0 | 1.1.0 | a path (`details["via"]`): findings of rebuilt or joined pipelines with linked functions |
| `live-validation` | 0.1.0 | 1.1.0 | [Live validation](#live-validation) |

## Rules that prevent false positives

Each rule comes from a real case. Every rule has a regression test (`tests/sem/test_regression_fp.py`,
or the stage B tests in `tests/lean/test_leanstageb.py` and the reference tests `tests/sem/test_sem_*.py`).
When you find a new false-positive pattern, fix the evaluator or the tiering rule (never filter
by kernel name), and add it to this table, to [BUGS.md](../BUGS.md) section C, and to the
tests.

| Rule | Why (the case it came from) |
|---|---|
| A GPU validation error is CONFIRMED only if the replay inputs were exact | Replaying a dispatch from an invalid snapshot made MLX's merge sort read threadgroup memory out of bounds with indices the real run never computed. |
| Same-value write/write is harmless | MLX FFT clamps out-of-range indices to the last element, so surplus threads rewrite the same value. |
| Write/write where every thread's *last* value is equal is harmless | PyTorch's int8 matmul epilogue zeroes a row, then writes the scale to the diagonal. The hardware keeps the order of one thread's writes to one location, so the result does not depend on the schedule. Decided at the end of the barrier interval. |
| Device buffers are modelled as the whole MTLBuffer | MLX negative-stride views bind the last element and read backwards. |
| Old AIR `[[threadgroup(n)]]` arguments are threadgroup memory | AIR 2.6 (Metal 3.1) encodes them as `air.buffer` in address space 3; read as a device buffer, the shared scratch aliased the input matrix. |
| Only recorded launches are analysed | Threadgroup sizes the library never uses produce races by the hundred. |
| Poison is reported only where it is used | LLVM legally hoists `nsw` arithmetic whose result may be unused. |
| Data-only integer overflow is SUSPECT | `nsw`/`nuw` poison that only reaches a stored value wraps on the hardware (MLX int64 `sum` over extreme values). Overflow is DEFINITE only when it reaches an address, a branch or a divisor. |
| Garbage deciding a branch matters only if the branch can write device memory | MLX `contig_scan_inclusive_logaddexp` runs a SIMD scan over all 32 slots of a partly filled threadgroup array and discards the unused lanes. Uninitialised or inactive-lane values deciding a branch are reported only if the branch's region (up to the immediate post-dominator) may store to device memory, decided statically. |
| Taint follows implicit flows through memory | A dynamic taint misses memory a store on the untaken arm of a tainted branch would have written, and memory a store through a tainted address left alone. A tainted branch taints the may-write set of the region it controls, and a store through a tainted address taints the allocation its pointer is based on, also when the address left the allocation and the store is dropped. Exact byte ranges keep true DEFINITEs next to tainted stores. As an independent net, a DEFINITE from a launch with generated bytes must survive three other fills of them (multi-fill re-run). The rules are those of the Lean model `lean/AIRLean/Taint/TaintNIFull.lean` ([lean.md](lean.md)). Tests: `tests/sem/test_taint_memory.py`. |
| A read-modify-write keeps the old value's taint | PyTorch `cumsum_contig_decoupled_*` claims tile ids with `atomic_fetch_add` on a counter whose snapshot was invalid; an untainted new value made later threadgroups index memory with an exact-looking huge tile id. |
| A racing read matters only where its value is used | PyTorch `torch.fft.fftn` runs in place, and surplus threads read rows their owners write, with their own stores gated off. A plain load that races with an earlier write of another thread is SUSPECT until its value reaches an observable use (a device store, an address, a branch, a divisor), then DEFINITE; a finding that depends on that value is SUSPECT. A read that comes first in the evaluator's order stays DEFINITE. |
| Cross-threadgroup accesses ordered by release/acquire atomics or fences are not races | Device-wide synchronisation (decoupled look-back scans, "last block" reductions, split-K semaphores) would otherwise be DEFINITE races, because threadgroups run one after another in the evaluator. Happens-before is tracked with vector clocks: release/acq_rel/seq_cst atomics and fences of device or system scope with `mem_device` in their `mem_flags` order the plain accesses around them; orderings Metal does not guarantee (threadgroup scope, missing `mem_device`, `threadgroup_barrier(mem_device)` used as a fence, LLVM IR fences) give SUSPECT; plain data published by a *relaxed* flag with no fence is a race (rule `race-relaxed-flag`; weak outcomes measured on M4, [apple-gpu.md](apple-gpu.md) 2). |
| A threadgroup waiting for a later threadgroup is SUSPECT `occupancy-hang`, not a race or a hang | Threadgroups run in index order in the evaluator. A thread that keeps reading the same value of an atomic, coherent or volatile location yields; when nothing in its threadgroup can change the location the threadgroup is parked and the next ones run. If a later threadgroup releases it, the kernel depends on co-residency ([apple-gpu.md](apple-gpu.md) 1.3). A spin on a location nothing in the dispatch writes (MLX `fence_wait`, written by the host) is SUSPECT `nonterminating` after a short budget. |
| Approximate values are taint | Fast-math division (`fdiv` with `fast`/`arcp`, computed as `a * rcp(b)` on the GPU, up to 1.74 ulp), `air.fast_*`, every transcendental (precise variants too: they are not correctly rounded on the GPU) and `air.dot`; also two Apple back-end deviations measured on M4 ([apple-gpu.md](apple-gpu.md) 4.1): fp32 precise sqrt, rsqrt and 1/x of a half converted to float, and the half conversion of a min / max / clamp upper bound / select with a float constant half cannot represent. A finding whose address, branch or divisor depends on such a value is SUSPECT; data-only dependence is unaffected. Exact: + - * (fp32, half, bfloat), fma, sqrt/rsqrt/divide in precise form, min/max, abs, copysign, rounding functions, conversions. Two measured exceptions make an approximate operation exact on a GPU whose tables were measured ([apple-gpu.md](apple-gpu.md) 4.6): the math functions of the measured tables (`airlean setup`, [usage.md](usage.md#airlean-setup)) wherever the compiler cannot rewrite the code around the call; and a fast fp32 division computed as `x * rcp(y)` with the measured reciprocal table, in the evaluator and the taint monitor. In addition, `lean/AIRLean/Sem/SpecUlp.lean` encloses float and half transcendentals in sound ULP intervals so ordered comparisons and integer conversions (`fptosi`/`fptoui`) whose interval lies strictly on one side of the threshold (or converts to one unique integer) remain DEFINITE while straddling comparisons or conversions stay SUSPECT. Packed FP8/FP4 and MX scale ops (`lean/AIRLean/Sem/PackedFloat.lean`) and M4 Pro-verified bit-exact tensor-op types (`lean/AIRLean/Sem/Tensor.lean`) are exact; unmeasured tensor layouts stay SUSPECT (`simdgroup_barrier` divergence and intra-threadgroup texture races are DEFINITE when inputs are exact and witness-replayed). The witness replay does not take the reciprocal table, so a fault that rests on such a division stays SUSPECT. |
| An fp32 product, quotient or fma below 2^-126 is a zero of its sign | Measured on M4 Pro ([apple-gpu.md](apple-gpu.md) 4.3): with fp32 denormals off, the GPU flushes a product, quotient or fma on its exact value, before rounding. The evaluator does the same (`Float.tinyFix`), so no value-based claim rests on a `2^-126` the GPU does not produce. |
| Same-SIMD-group conflicts are SUSPECT, and say whether they are convergent | Convergent store-then-load inside one SIMD group was never stale on M4; accesses in different arms of a divergent branch run in a back-end-chosen order that can differ from the evaluator's. A collective orders two lanes' accesses only if both took part in it. |
| Two-word int64 atomic adds are SUSPECT `atomic64-emulation` | PyTorch `c10::metal::AtomicType<long>::atomic_add` adds the low and the high word separately: the final sum is right, but the 64-bit update is not atomic. Reported when two threads do it on the same 8-byte slot. |
| Values returned by contended atomics are schedule-dependent | Which old value a `fetch_add` / `exchange` / `compare_exchange` returns is the schedule's choice, even for the first thread to arrive, so such results are tainted: an address, branch or divisor that depends on them gives SUSPECT. An atomic load is tainted when another thread wrote the location atomically and no threadgroup barrier orders the write before the load. A spin-wait (`while (load(flag) != 1)`) clears the taint at the loop exit, so a plain read after it can still be a DEFINITE race; `if (load(flag) == 1) read` is SUSPECT. Known gap: a load that comes, in the evaluator's order, before a write another schedule could put first. Lean: `lean/AIRLean/Model/Atomics.lean`. |
| Returning before a barrier that others execute is SUSPECT `barrier-divergence` | Undefined per the Metal specification (`lean/AIRLean/Model/Barriers.lean`, `barrier_deadlock`), but it completes on Apple GPUs (exited threads do not block). Never DEFINITE; the message says "UB per the Metal spec; completes on Apple GPUs". |
| A read past the bound *tensor* that stays inside its MTLBuffer is `oob-tensor`, decided by where the value goes | PyTorch's MPS allocator rounds every storage's MTLBuffer up (and reuses larger buffers), so `embedding_bag` with index == num_weights read the row after the weight without leaving the MTLBuffer: neither shader validation nor the whole-buffer model sees it. The recorder records each read-only aten input's storage (`BufferBinding.extent`; arguments the op may write are skipped, a resize moves them). Bytes outside that storage read as "stale" garbage, reported when the value reaches an address, a divisor, a branch that controls device stores, or a device store into a tensor's storage. DEFINITE only with an exact extent and no taint. Only the storage is the extent, never the view. MLX and Inductor kernels get no extents, so their padding reads are never reported. Tests: `tests/sem/test_sem_extent.py`. |
| A read past a byte range the program declared is `oob-annotated`, never CONFIRMED | The same rule as `oob-tensor`, with the extent from `airlean.client.extent(buffer, offset, nbytes)` (`extent_src: "annotation"`; [api.md](api.md)) for programs whose tensors share one MTLBuffer (ggml). The extent is the program's word, so a wrong annotation would make a wrong finding: it is its own kind, its message says "per the program's annotation", no rule makes it CONFIRMED, and it is in preview. A tensor extent wins over an annotation on the same binding. |
| `freeze` keeps inactive-lane and stale garbage | `freeze` stops LLVM poison, but garbage the hardware returned stays garbage. Inductor's emulated 64-bit `simd_prod` / `simd_max` freeze the accumulator in each shuffle iteration, which hid inactive-lane reads that reach the output (pytorch/pytorch#207536). Poison, undef and uninitialised values still become plain taint at a `freeze`. |
| An exclusive SIMD prefix excludes the lane's own input | ggml `kernel_cumsum_blk_f32` gave a false DEFINITE uninit-read: the shadow of `simd_prefix_exclusive_*` / `quad_prefix_exclusive_*` included the lane's own input. It covers the lanes below only. |
| Garbage times a clean exact zero is SUSPECT | MLX `affine_qvm_*` on a vector shorter than 32: lanes past its end multiply unloaded weights by scale 0 and x 0. The product is 0 for any finite garbage, so an `fmul` or `fma`/`fmuladd` product of garbage and a clean ±0 is tainted, not garbage: its use is reported as SUSPECT, with the note that it changes the result only if it is inf or NaN. |
| A constant filling operand read from an inactive lane is SUSPECT | torch `count_nonzero_prefix_sum_*` and `scatter_nonzero_indices_*` (`torch.nonzero`) scan with `simd_shuffle_and_fill_up(v, 0, d)` over a partial SIMD group; the lanes below `d` take the filling operand, the same constant in every lane, and the results were correct on M4. The lane gets the constant (what M4 returns), tainted. Data operands read from inactive lanes stay DEFINITE. |
| GPU pointers stored in memory are resolved, or the access is SUSPECT `unresolved-pointer` | PyTorch `ampNonFiniteCheckAndUnscale_*`, `index_put_*` and `index_select_*` read through device addresses the host wrote into a buffer or a `setBytes` blob. The recorder lists each stored pointer (`Dispatch.pointer_fixups`) and the buffers it points into (`Dispatch.resources`). It lists every aligned 8-byte value inside a buffer's GPU address range, so in numeric data a fixup can be a coincidence (two `uint32` indices can form one). The element type of the holder decides (`lean/AIRLean/Rec/Case.lean`, `pointerHolder`): floats, halves, bools, integers narrower than 8 bytes and structs or arrays of only such numbers are never rewritten; byte buffers (`char*`, as ggml binds every tensor) get a tainted pointer; 8-byte integers keep the raw GPU address; pointers and other structs get the pointer. A raw GPU address that lies in a recorded buffer of the launch is moved into that buffer; any other access through one is SUSPECT `unresolved-pointer`, never an out-of-bounds finding. Tests: `tests/sem/test_sem_pointers.py`. |
| A buffer bound with `setBuffer:nil` is a null pointer; one never bound is SUSPECT | PyTorch `fused_adam_*` bind an absent `grad_scale` / `found_inf` with `setBuffer:nil` and test `if (found_inf && *found_inf == 1)`. The recorder lists such indices (`nil_buffers`, [recording-format.md](recording-format.md)); the kernel gets a null pointer there (the null test fails on the GPU too). An index never bound stays SUSPECT: Metal does not say what it holds. A null access is DEFINITE only when its address cannot come from such an unbound argument, and the witness replay never confirms a claimed fault in an unbound buffer. Tests: `tests/lean/test_leanstageb.py::test_lean_engine_access_of_an_unbound_buffer_is_suspect`, `tests/lean/test_lean_replay.py::test_claimed_fault_in_an_unbound_buffer_is_not_confirmed`. |
| An in-bounds access through a pointer that left its object is SUSPECT `gep-roundtrip` | PyTorch `sort_block_*` and MLX `block_sort` compute `tv + st + hsz + diag - p`, whose intermediate pointer can lie past the threadgroup array before `- p` brings it back. An `inbounds` GEP outside its object is poison in LLVM IR, so the access is UB at the IR level although it lands inside the object. Reported as `oob-read` / `oob-write` with `details.rule` `gep-roundtrip` and the advice to add the offset once (`p + (a - b)`). Never DEFINITE: a miscompile would show as wrong output. |
| A misaligned access whose elements are naturally aligned is SUSPECT | An MPSGraph kernel loads pairs of floats as one 8-byte-aligned vector from a tile with an odd row length; Apple GPUs access each element at its own address ([apple-gpu.md](apple-gpu.md) 3.4), so the load reads the intended bytes. An access below element alignment, such as a float at an odd byte offset, stays DEFINITE. |
| An element-aligned misaligned load is CONFIRMED only when the GPU result is a merged load's | Apple's back end merges consecutive such loads, and the merged load reads from the address rounded down to 4 bytes ([apple-gpu.md](apple-gpu.md) 3.4). Stage D (`airlean.gpu.diffexec`) makes the finding CONFIRMED (`details.observed`), with a CONFIRMED `gpu-interp-mismatch`, only when the per-element result differs from a GPU result that is the same in 3 runs, and a re-run that reads such loads from the address rounded down to 4, 8 or the vector alignment matches the GPU on every compared element. Every threadgroup must have run, with no other cap. Tests: `tests/sem/test_diffexec.py`. |
| A float compare-exchange loop decided by a float compare is DEFINITE `float-cas-compare` | Static AIR lint (`airlean/air/lint.py`, decided by `verdictcheck` `lint`): an `air.atomic.*cmpxchg*.f32` whose returned value feeds an equality `fcmp` (`oeq`, `ueq`, `one`, `une`) that decides a branch. The hardware exchange compares bits, the loop compares floats (+0 == -0, NaN), so a failed exchange can end the loop and lose that thread's update. Whether the loop exits is a fact of the shipped code, so it is DEFINITE. The lint runs on the binary that ships, because the current offline compiler emits a bitwise `icmp` for the same source. |
| A barrier in thread-dependent control flow is only a SUSPECT `lint-lead` | `python -m airlean.air.lint` (`barrier_leads`, Lean's `verdictcheck` `barrier-leads`) flags a branch on a thread or lane position whose sides reach different threadgroup barriers first; returning paths are ignored. It is a lead, not a finding of a launch: the verdict is stage B's `barrier-divergence` on a recorded launch. It does not run in `airlean analyze`. |
| Short `setBytes` blobs are checked by stage B's byte bounds, not a static `air.arg_type_size` lint | Stage B (`leaneval` + `monitorcheck` + `airlean-check`) models each `setBytes` binding with its exact recorded byte length (`BytesBinding.data`), so any load past the blob's end is already reported as `DEFINITE` `oob-read` (e.g. reading field `c` at offset 8 of an 8-byte blob for a 16-byte struct). A separate static `setBytes < air.arg_type_size` lint is therefore omitted: kernels that legitimately pass a shorter prefix struct and never load trailing fields remain clean. Tests: `tests/recorder/test_setbytes_short_blob.py`. |
| `DEFINITE` OOB findings carry `primitive` and `input_controllable` labels | `airlean/checks/controllability.py` classifies each `DEFINITE` OOB finding's primitive (`device-oob-read`, `device-oob-write`, `threadgroup-oob-read`, `threadgroup-oob-write`, `setbytes-oob-read`, `tensor-oob-read`, `annotated-oob-read`) and replays the witness threadgroup in Lean (`leaneval`) with single-byte input perturbations. `details["input_controllable"]` is `True` only when flipping one input byte moves the fault address of the same `(kind, line)` to a different address, and is surfaced in SARIF `properties` (`primitive`, `input-controllable`). It never changes `tier`. Tests: `tests/symb/test_controllability.py`. |

Messages that carry measured facts (no tier change): uninitialised threadgroup and thread reads
say that M4 reads 0 (a repro there is usually silent); threadgroup out-of-bounds accesses that
stay inside the threadgroup's total allocation say that the validation layer cannot see them
(never CONFIRMED by replay; a write corrupts the neighbouring variable); grid-overflow launches
state how many threadgroups the GPU actually executes, `ceil((N mod 2^32) / T)`.

## Inter-dispatch findings (`airlean/hazard/`)

| Kind | CONFIRMED | DEFINITE | SUSPECT |
|---|---|---|---|
| `dispatch-race` | DEFINITE, and a GPU replay of the pair in one concurrent encoder without a barrier differs from the (stable) result with a barrier | Two operations are unordered (rules below); the access sets are complete or the conflicting bytes are untainted; a write of one overlaps a read or write of the other; the written value (from an access set that ran every threadgroup) differs from what the other side sees otherwise; and that kind of unordered pair, in that direction (RAW, WAR or WAW), was observed to overlap on M4 (`OBSERVED_UNORDERED`, [apple-gpu.md](apple-gpu.md) 6) | Buffer-level overlap only (kernel not analysed, tainted addresses, threadgroups not run within the time limit, a grid over 65,536 threadgroups), same-value writes, partial barriers, two encoders of one command buffer, command buffers serialised by timing, a command buffer whose queue is unknown, a blit ahead of the dispatch in one queue, two blits, an ordinary dispatch followed by an indirect command buffer command in a concurrent encoder |
| `launch-limit` | A sentinel replay of the recorded launch changes no byte of any bound buffer (skipped), while a control launch of the same kernel within the limit on the same bytes changes some | Threads per threadgroup above the pipeline's `maxTotalThreadsPerThreadgroup` or 1024 (measured: skipped silently); threadgroup memory above 64 KiB (measured: corrupt) | Threadgroup memory between 32 KiB and 64 KiB (works on M4; a portability violation) |
| `gpu-error` | The command buffer completed with status Error and later work bound its buffers | - | Status Error, nothing used its buffers afterwards |
| `host-race` (preview) | - | A guard-mode trap shows the CPU reading a byte that a dispatch of a committed, not yet completed command buffer writes exactly, with a value (from an access set that ran every threadgroup) that differs from the byte before; the command buffer waits for and signals no event and none ahead of it in its queue waits for one; its kernel uses no atomics, fences, coherent or volatile accesses; and no system call failed under the guard | A CPU write (its value is not recorded), a blit, an unknown or tainted access set, an unknown status, an event the CPU may synchronise with |
| `unwritten-read` (preview) | - | A launch of an `mx.fast.metal_kernel` kernel leaves bytes of an output unwritten (an access set that ran every threadgroup, no write at an unknown address), nothing earlier in its command buffer may write that output, and a later dispatch that binds the buffer before any other writer uses those bytes, run with them uninitialised, as a stored value, an address, a divisor or a branch that controls device writes; both snapshots hold the bytes alike, the reader's holds the values the kernel wrote, the use is untainted and the reader writes none of those bytes | The snapshots miss some of the bytes or do not show the kernel's values, a tainted use, generated inputs in the reader's run, the reader writes some of the bytes |

`host-race` reads the trap events of the recorder's guard mode (`MTLREC_GUARD=1`,
[recording-format.md](recording-format.md), "Guard mode events"), which installs `mprotect`
`PROT_NONE` page guards and a `SIGBUS`/`SIGSEGV` handler in `interpose.m` to log CPU accesses
to in-flight GPU buffers. A trap is not a race when the command buffer, or one committed after
it to the same queue, completed or was waited for before it, when the program saw a shared event
that the command buffer signals after the operation, or when the trapped byte is outside a
complete, exact access set (a neighbour on the same page).

`unwritten-read` (`airlean/hazard/unwritten.py`): MLX allocates a custom kernel's outputs
uninitialised from its buffer cache unless the call gives `init_value`, so bytes the kernel
does not write hold an earlier array's data. When the two snapshots of an unwritten byte differ,
something the trace does not show wrote it: no finding. A blit copy of the output is followed
one step. A reader that only copies the garbage into elements the program later discards still
gives a DEFINITE: the check does not follow values a dispatch stores. At most 64 producer
launches of a process are run, and at most 2 readers of one (producer kernel, output, reader
kernel) shape; the work these caps skip is a coverage note. Only `custom_kernel_` launches with
source are producers: for other kernels the recording does not say whether an output's old
contents are garbage or an input donated to it.

A `gpu-error` names the error class of its `MTLCommandBufferErrorDomain` code (page fault,
invalid resource, timeout, out of memory, not permitted, internal, ...; `error_class` in JSON).

Ordering rules (each errs towards "ordered", so a sync object the recorder misses can only hide
a race). `lake exe airlean-bin hazardcheck` decides every pair with the Lean model of
`lean/AIRLean/Hazard/CmdOrder.lean` ([lean.md](lean.md)):

| Rule | Why |
|---|---|
| Serial compute encoders and blit encoders order their commands; a concurrent encoder orders two dispatches only through a memory barrier between them whose scope includes buffers, or whose resource list contains the buffer | Metal specification; measured on M4 (`hazards.ordering`): a concurrent encoder without a barrier read stale data. |
| Commands of one `executeCommandsInBuffer` call in a serial encoder without a `setBarrier` between them are unordered (`icb-call`); separate calls are ordered. Recordings before format 2.2 do not say which call ran a command: there every such pair is ordered | Measured on M4 (`hazards.ordering_icb`, [apple-gpu.md](apple-gpu.md) 6). |
| A barrier that covers only textures or other resources gives SUSPECT (`concurrent-encoder-partial-barrier`), never DEFINITE | On M4 every such barrier still ordered the pair. |
| Across encoders and command buffers of one queue only *untracked* buffers can race: Metal orders tracked buffers there, and two passes that bind the same tracked buffer, one of them at an argument not declared read-only, are ordered as a whole, in queue order. Across queues tracked pairs are candidates too, SUSPECT only (`cross-queue-tracked`) | Tracked pairs across command buffers of one queue were never stale on M4; across queues they were (`hazards.ordering`, `hazards.tracked_pass_edge`, `hazards.ordering_blits`). MLX allocates every buffer untracked; heaps default to untracked. |
| Fences (`updateFence`, then a `waitForFence` after it in call order or in the queue), events (`encodeSignalEvent` or `setSignaledValue:` with a value at least the waited one) and host synchronisation (`waitUntilCompleted`, a final `status` read, a shared event seen on the CPU) before a later commit or `setSignaledValue:` order a pair; chains of them in any mix are followed, in either direction (the later-encoded operation may run first) | MLX orders its encoders with fences and its streams with events. Tests: `tests/hazard/test_hazard.py::test_cmdorder_orderings_are_not_races`. |
| Two encoders of one command buffer without a fence give SUSPECT (`cross-encoder`, or `cross-encoder-mtl4` for Metal 4 encoders without a barrier/fence) | Unordered by the specification, but never observed to overlap on M4. |
| A command buffer that had completed before the other was committed, without the program looking, gives SUSPECT (`*-serialized`) | The program may have synchronised in a way the recorder does not see (a semaphore in a completion handler; MLX's `CommandEncoder::end_encoding` does this). |
| Read/read pairs are dropped using the AIR before any run: read-only arguments, constant address space, unused arguments, stale bindings the kernel does not declare, arguments disabled by a function constant | MLX leaves earlier bindings on the encoder (Metal keeps encoder state). |
| Operations of a command buffer that was never committed are skipped | A recording cut short has uncommitted command buffers whose fence waits were never encoded (MLX encodes them at `endEncoding`). |
| An access set larger than 256 MiB (`ACCESS_MAX_BYTES`) is unknown: the pair can only be SUSPECT | Keeps the analysis of very large recordings within a few GB of memory. |
| Access-set runs cover every threadgroup: the usual sample first, then all others, until the time limit; grids above 65,536 threadgroups (`ACCESS_MAX_THREADGROUPS`) stay sampled. Only complete, untainted access sets drop a pair as disjoint; otherwise the SUSPECT says how many threadgroups ran or that addresses depend on bytes the recording does not hold | ggml binds every tensor of a graph in one MTLBuffer at its offset, so sampled runs left most of its pairs SUSPECT. |
| A GPU address the recorder's pointer scan found in a dispatch's bound bytes, and a buffer made resident with `useResource`, are reachable only when the kernel's AIR can form a pointer from data: a load of a pointer-typed value, `inttoptr`, an atomic returning a pointer, or a call outside the module that is not an AIR or LLVM intrinsic (`bindings._forms_pointers`) | LLVM IR derives every other pointer from arguments, globals and allocas. MLX kernels whose bound data (bool masks) happened to equal a GPU address inside another MTLBuffer gave SUSPECT pairs. |

## Metal API findings (`airlean/hazard/apicheck.py`, preview)

From the recorder's events; the producers are in preview, so SUSPECT without `--preview`.
Decided by `lake exe airlean-bin apicheck`, proved in `lean/AIRLean/Api/ApiRules.lean`
([lean.md](lean.md#what-lean-decides)). No rule makes these
findings CONFIRMED.

| Kind | DEFINITE | SUSPECT |
|---|---|---|
| `use-after-free` | A buffer was freed (its dealloc, seen by the recorder) while a command buffer with unretained references that uses it was committed and not completed; a command of it reads or writes the buffer (a blit from or to it, or a dispatch that binds it at an argument its kernel's AIR declares and uses); and either it was committed after the free, or the program can have learnt of no finished work in it: no command buffer that is it or may be queued behind it was seen done at or before the free (a host wait, a completion, a status read), and none committed before the free signals an event or runs a kernel that may hand data to the CPU through memory (an MLX fence update, atomics, coherent or volatile accesses) | The buffer was made purgeable while a command buffer used it (whether Metal defers purging is not measured); the program may have learnt of the finished work in one of those ways; no command is known to access the buffer (only bound as encoder state at an index the kernel does not declare or use, `useResource`, no AIR) |
| `api-concurrent-use` | Two threads were inside hooked methods of one compute or blit encoder at once | - |
| `non-resident` | A kernel accessed, through an exact GPU address, a buffer that was not made resident for its launch (not bound on its encoder, not given to `useResource`, its heap not to `useHeap`, never added to a residency set); the process was recorded with the API census (`MTLREC_CENSUS=1`), which is complete and names no unhooked residency call; and the encoder made nothing resident after the launch | The address depends on unknown data, or the residency information is incomplete (`details.residency_incomplete`) |

Stage B reports `non-resident` (SUSPECT, `details.exact_address`) where it would follow the
pointer: such an access reads unknown data, as on the GPU, and a store is dropped.
`apicheck.promote_residency` makes it DEFINITE (source `api-residency`, preview), and
`airlean-check` witness-replays the address (`verify.REPLAYED_RULES`).
The recorder errs towards resident: an allocation ever added to any residency set counts.

With `record(..., api_validation=True)` (or `MTL_DEBUG_LAYER=1` in the environment) the program
runs under Metal's API validation layer, errors logged instead of aborting. The messages of a
curated list (`apicheck.VALIDATION`) become findings of their kind, source `api-validation`,
DEFINITE: today the layer's "destroyed while still required to be alive by the command
buffer" (`use-after-free`) and "missing Buffer binding at index" (`gpu-validation`). Style warnings (unused bindings, empty encoders) are not findings.
Only what the program's stderr still holds is read (its last 64 KiB).

The recorder keeps only weak references to the buffers bound to an encoder, so it does not keep
a freed buffer alive. It still holds a buffer until commit when its CPU snapshot is checked
then, and until completion with `MTLREC_AFTER=1`; a free in that window shows at the time the
recorder lets go, or not at all.

## Non-termination (preview)

A thread that exceeds stage B's step budget is SUSPECT `nonterminating`, unless the evaluator
proves that it never terminates: then `infinite-loop` (rule `infinite-loop`). The thread runs
on, block by block, until the same block is entered with the same register values (Brent's
cycle detection, floats compared by their bits, at most 65,536 block entries), and between the
two entries:

* every computed value, phi move and branch condition is exact;
* no atomic, fence, barrier, SIMD-group operation, call of a defined function or allocation
  runs (pure math intrinsics only);
* every load reads constant memory, a buffer or threadgroup variable that no write of the
  kernel may reach (the targets of all its writes are known; a texture write reaches the
  buffer backing the texture), or the thread's private memory that no store of the cycle
  writes.

Stores are allowed: they never feed a load of the loop. A launch with an out-of-bounds write,
before or during the cycle detection, is not proven. A spin on memory other threads or the host
write stays SUSPECT (`occupancy-hang` above). A loop without side effects that never terminates
is also undefined behaviour (LangRef `mustprogress`): the back end may drop it, so the GPU may
not hang, but the kernel is wrong either way. `airlean-check` witness-replays `infinite-loop`
(`verify.REPLAYED_RULES`), and the kind stays gated in preview without `--preview`. Stage B's
implementation is in `lean/AIRLean/Sem/Finder.lean`; `tests/sem_ref/loops.py` is the reference
the tests compare it with.

## Precision (`analyze --precision`, `airlean/checks/precision.py`)

An opt-in mode: launches with exact inputs (one per kernel and code, at most 50) run again in
the Lean evaluator (`leaneval --precision`) with a shadow of every float value of `fadd`,
`fsub`, `fmul`, `fdiv`, `fneg`, `fpext`, `fptrunc`, `select`, phi and the calls `fma`,
`fmuladd`, `sqrt`, `fabs`, `exp`, `exp2`, `log`, `log2`; every other value (loads included) is
its own shadow. The shadow is an exact rational; values computed through `sqrt`, `exp` or
`log`, or longer than 4,096 bits, are binary64 estimates, and the report says which.

An operation is reported as SUSPECT `precision-loss` when its result loses at least k
significand bits against its shadow (k = 12 for float, 5 for half, 4 for bfloat) on at least a
quarter of its executions, and on one of them its operands lost fewer than k: the operation
where the loss starts. The cause is `cancellation`, `underflow`, `amplification` (exp, log,
sqrt) or `accumulation` (a running sum in half or bfloat that absorbs its addends). Never above
SUSPECT: losing precision on some inputs is not a bug without a contract; a reference oracle
(the fuzzer, 3/3 runs) decides that. The mode is a run of its own and does not change the
default run of `analyze`. A launch the evaluator cannot take (a sparse buffer, a fast division
without the GPU's reciprocal table) is not run, and the log says so; a run stops at a fault,
keeping what it saw until then. Which operations are reported, their bits and cause are decided
by `lake exe airlean-bin nancheck` (`lean/AIRLean/Nan/Birth.lean`, [lean.md](lean.md)) from each
operation's counts and worst crossing, which Lean recomputes; without a current `nancheck` or
`leaneval` the run stops (exit 4).

## Neighbour-fill confirmation (`analyze.confirm_by_fill`)

GPU validation does not see every out-of-bounds access (some reads past the end of a buffer
are not reported). With the GPU on, each DEFINITE `oob-read` / `oob-write` of stage B past the
end of a device buffer, in a launch whose inputs are all exact, is replayed with the buffer
extended past its end (at most 16 MiB): the claimed bytes hold a sentinel, every other new byte
0, and the launch runs four times without validation, with sentinels A, B, A, B
(`airlean.gpu.check.neighbour_fill`). A read is observed when the outputs differ between A and B and the
two runs of each sentinel agree; a write when the claimed bytes no longer hold the sentinel.
Observed: CONFIRMED (`observed` = `neighbour-fill`, `fill`), in preview; without `--preview` the
finding stays DEFINITE and its message says what the GPU showed. As in the validation triage,
the evidence is the address, not the thread: some thread of the launch accessed exactly those
bytes. At most 8 findings per run are checked (stats `fill:observed`, `fill:not-observed`).

## SUSPECT auto-triage (`--triage`)

`analyze_dispatches(..., triage=True)` (`airlean analyze|check|dev suite analyze|dev fuzzsan
--triage`) re-examines SUSPECT stage B findings. Promotion needs the evidence the target tier
needs; dismissed findings leave the report (`Analysis.dismissed`, reason in
`details["triage"]`).

1. **Benign races** (same-value writes, every writer's last value identical, the read of a
   test-and-set `if (flag[i] == C) store(flag[i], K)` against that store): dismissed by default
   (`analyze.dismiss_benign_races`, without needing `--triage`). Not
   benign, and kept as SUSPECT: identical values in a run where an atomic returned a value from
   shared memory (another schedule may give other values), and a last-value overlap on a word
   with more writers than `max_records_per_word` (an unrecorded writer may differ). The
   conditions are proved in a model (`lean/AIRLean/Model/BenignRaces.lean`, [lean.md](lean.md)). Benign same-value
   writes are recognised before the same-SIMD-group rule, so lock-step lanes writing the same
   value are dismissed as well.
2. **Out-of-bounds on a device buffer of a dispatch with exact inputs:** the GPU validation
   replay of that dispatch decides. The same operation at the same offset of the same binding,
   reported in the device or constant address space: CONFIRMED, unless that offset is also past
   another buffer of the launch (a validation report does not name the buffer). A clean replay
   of every thread dismisses a write, but only when the claimed access lies outside the whole
   MTLBuffer (what validation checks); a read stays SUSPECT with a note in
   `details["triage"]`, because validation misses some reads past a buffer.
3. **Taint from unknown inputs** is handled before stage B: of the launches that share a launch
   signature, stage B analyses one whose inputs are all exact (snapshots or stage A's chained
   replay), so a finding that the real data makes DEFINITE already is.

Dispatches recorded as "(unsupported)" (linked functions the recorder could not describe,
visible function tables the recording does not describe) are not replayed on the GPU and are
left alone.

## Apple code

A dispatch runs Apple code when its library lies under `/System/`, when an image under
`/System/` created its library or pipeline (`caller_image`), or when its pipeline links or its
stitched library uses functions from there (`linked_libraries`). Without `--apple-air` it is
not disassembled and not analysed beyond stage A (the GPU validation replay and the sentinel
guards below) and `--live-validation`. With it, AIRLean prints a one-line notice: the
disassembly happens on your machine, the macOS licence restricts it, and the result stays in
the local cache. Every CONFIRMED or DEFINITE finding about Apple code becomes SUSPECT with
`details.apple_code` and `details.apple_tier` set (`pipeline.cap_apple`, applied in
`analyze_dispatches`, again after its triage and neighbour fill, and to the final list of
`analyze.run_pipeline`). Without source there is no root cause, the model of Apple's AIR is not
checked against Apple's compiler, and a replay or a validated run cannot tell a fault from an
internal contract of Apple's code (padding it allocates, buffers it sub-allocates). Tests:
`tests/targets/test_apple_code.py`, `tests/targets/test_apple_frameworks.py`.

### Sentinel guards

Validation may not instrument every Apple pipeline (binary archives) and does not see every
access, so stage A also replays each launch of Apple code whose inputs are all exact four times
without validation, every bound MTLBuffer followed by 16 KiB of sentinel A, B, A, B
(`airlean.gpu.check.guard_findings`, the neighbour fill's method). A write past a buffer is observed when
its guard no longer holds the sentinel (`oob-write`, with the binding and offset); a read when
the bound bytes differ between A and B while the two runs of each sentinel agree (`oob-read`; a
nondeterministic launch gives none). Source `sentinel-guard`, always SUSPECT (it has no tier
rule, so the tier guard refuses anything higher). A guard finding of the kind validation already
reported for the launch is dropped. Launches whose buffers hold GPU pointers (their targets get
no guard) or that bind more than 256 MiB get no guarded replay.

## Linked and stitched functions

For a pipeline built with `MTLLinkedFunctions`, the recorder writes each linked function with
its library's provenance (`linked_functions`: name, source or library path, compile options,
function constants, and for a stitched library its functions and graphs, for a library MPS
built from a DAG its description and functions), its call-site groups (`linked_groups`) and the
libraries involved (`linked_libraries`). The origin says `linked-functions`, or
`linked-functions(unsupported)` when a function cannot be rebuilt (binary functions, a library
of unknown provenance).

- **Stage A** rebuilds the pipeline with the same functions, stitched and DAG libraries
  included, and fails the replay when one cannot be resolved. A launch that binds visible
  function tables the recording describes (format 2.1 `function_tables`, origin
  `function-table`) is replayed with the tables rebuilt; one that binds another stays
  `function-table(unsupported)` and is not analysed. Dynamic libraries
  (`MTLCompileOptions.libraries`, `preloadedLibraries`) are rebuilt from their recorded source
  or file.
- **Stage B** joins the kernel's AIR with the AIR of each function it calls
  (`pipeline.link_visible`, `xcrun metal-link`), or with the module's own definition when the
  function is linked from the kernel's own library. It also materializes stitched libraries and
  function-constant-specialized linked functions into linkable AIR, and reads Apple's libraries
  only with `--apple-air`; it refuses DAG libraries and a function the module defines that the
  pipeline links from another library. A function the pipeline does not link stays declared: a call
  to it stops the run ("external function ..."), and what was found before stays SUSPECT. A
  function of a recorded dynamic library is linked like a linked function; one defined in two of
  them, or in an unrecorded one, stops the run. A call through a recorded table becomes a switch
  over its entries with a direct call each (`lean/AIRLean/IR/Devirt.lean`): a thread that calls
  an entry not set or past the table stops the run. A call through any other function pointer (a
  `[[visible]]` function chosen at run time) stops the run too.

The repeat-run nondeterminism check skips such pipelines (the linked functions may use
atomics). Findings of both paths carry `details.via` = `linked-pipeline`, a preview path. The
kernel's code identity (`details.code`) includes the linked functions, and such launches are
never served by the result cache.

## Live validation

`check --live-validation` runs the program a second time, after the recorded run, under shader
validation and the API validation layer (errors logged, not fatal), with the recorder writing no
snapshots and the output discarded. Shader validation instruments every pipeline the process
builds, so it also checks the launches stage A cannot replay: MPS, MPSGraph and Core ML
pipelines. Each report names its kernel; the first launch of that kernel in the recorded run is
the finding's witness. Validation zero-fills invalid loads and drops invalid stores, so a report
can be the effect of an earlier one: only the first report of the run, an invalid load or store
in a kernel that is not Apple code and whose name stands for one code in both runs, is
CONFIRMED (source `live-validation`, preview); every other report is SUSPECT. Pipelines built
with binary archives may run code validation did not instrument (`binary_archives` in the
recording): the coverage block names those kernels as "validation coverage unknown". The API
layer's curated messages become `api-validation` findings. The second run's recording is
deleted with the first.

## Known-bug labels (`findings.label_known`)

Every finding is matched against a table of known bugs at the level of a kernel family: its
kind, a glob of the kernel name, sometimes a condition on the message or details, and the
affected versions. The table is Lean's (`knownBugs` in `lean/AIRLean/Verdict/Guards.lean`) and
the entries of the bug folders (`known_bugs.json`, `airlean/engine/bugdb.py`), placed by their `order`. A
match adds `details.known_bugs` (id, title, upstream link, the version checked) and a line under
the entry:

```
  known bug: mlx#4740 (FFT reads and writes past the buffer in a partial threadgroup; ml-explore/mlx#4740)
```

A label never hides a finding or changes its tier: the same kernel can have a new bug of the
same kind, and several entries can match one finding.

Some entries are documented library behaviour, not bugs: PyTorch's `index_put_` with
`accumulate=False`, `scatter_` and `index_copy_` write duplicate indices in an unspecified order
(their documentation says so), a true write/write race in `index_put_{8,16,32,64}bit`,
`scatter_set_*` and `index_copy_*`. Such a finding keeps its tier, its line starts with
`documented behaviour:` and says how to change the call, and the advice is to change the call,
not to report the library. The deterministic kernels (`index_put_serial_*`, used under
`torch.use_deterministic_algorithms(True)`) and the accumulating ones get no such label.

Versions. Library entries check the version of the owner label (`library mlx 0.32.5`). Code
whose library the recording does not tell (runtime source, a metallib elsewhere) is matched
without one, and the line says "version not recorded: check it", but only by entries of a
library that ships code that way: runtime source is never MLX's (MLX's is `generated code (MLX
JIT)`), and a metallib file is MLX's only when it is `mlx.metallib` and never PyTorch's (which
passes its metallib as data). Your own kernels and Apple framework code never match a library
entry. An entry gives either the first fixed release of each release line (`fixed`,
OSV-style: later release lines have the fix too) or the newest release seen affected
(`last_affected`). From `last_affected` the fix is taken to be the next patch release for MLX,
which releases from main, and the next minor release for PyTorch, whose patch releases come from
release branches with cherry-picks only. The fuzzer's table uses the same rule. Apple entries
(Apple's compiler, any owner) are keyed by the macOS version the analysis runs on: from the
first version seen affected to the first fixed one.

## Grouping

The text report and the `--report` file show findings of one root cause as one entry
(`findings.root_cause`); `--json` keeps every finding and gives each the number of its group.
Grouping changes no tier, and findings of different tiers or kinds are never grouped. Two
findings are grouped when they are of one tier and kind and share the first anchor of this list
that applies to them:

| Anchor | Findings | Why one root cause |
|---|---|---|
| Buffer | `dispatch-race` on the same MTLBuffer of one process | one missing ordering around that buffer |
| Other access | `race` in one kernel and code whose other access is on the same line, a different line from its own | one missing barrier before that access |
| Witness threads | the same pair of witness threads in the same launch, in one kernel and code (barrier divergence at every barrier after one early return, same-value writes) | one divergence or one access pattern |
| Family | SUSPECT findings (without a witness thread pair) of the same kind and kernel family | collapses noisy per-specialisation SUSPECT leads into one family |
| Place | CONFIRMED/DEFINITE findings in one kernel and code at the same source location or AIR line | the same code across launches |

Each entry ends with one line of what to do about its kind (`findings.ADVICE`). For SUSPECT
that line first says how to check that the finding is real: `--triage` for stage B's races and
out-of-bounds accesses, this document for the others.

## Witness certificates (`--witness DIR`, `airlean verify`)

`airlean analyze|check --witness DIR` writes one small JSON file per DEFINITE finding (or
CONFIRMED from DEFINITE) of stage B that has a witness thread, and per DEFINITE `launch-limit`
of the launch check ([airlean/engine/verify.py](../airlean/engine/verify.py), schema `airlean-witness`
version 2). It holds:

- the recording's path and the launch: process, image, seq, kernel, code identity, grid and
  threadgroup size, the byte offset and sha256 of its dispatch line, the sha256 of its source
  and its library path;
- the path and sha256 of the AIR stage B ran;
- one entry per binding and pointer target: the sha256 and length of the bytes stage B got (and
  of the bytes before its offset), where they came from (`snapshot`, `chained` from stage A's
  replay, `window` or `unknown`) and whether they were exact (`valid`);
- the witness thread(s) and threadgroups, the fills of the bytes the recording does not give,
  and the schedule choices (null until the Lean evaluator fills them);
- the finding: kind, tier, AIR line, the fact checked (`alloc`, `offset`, `bytes`, `size`,
  `rule`, `use`, `use_line`), and `bitcode_sha256` / `finding.trust` (a copy of the finding's
  `details.trust` record; `--witness` writes certificates for stage B and launch findings only).

Version 1 certificates (without the line, the AIR path, the byte counts, the witness
threadgroups and the schedule) are still read.

`airlean verify CERT.json ...` re-checks each certificate without the analysis that wrote it.
It runs `lake exe airlean-bin airlean-check` on each certificate, which reads the launch and the bytes from
the recording with its own Lean reader (`lean/AIRLean/Rec/`, [lean.md](lean.md)) and:

1. reads the launch from the recording again (only that line's snapshots) and compares the
   launch fields;
2. checks that the witness thread lies in the grid, and that an out-of-bounds access lies
   outside its size, which must be a size the recording gives that binding (its length, logical
   length or allocation); a `launch-limit` needs an axis with more than 2^32-1 threads;
3. reads the input bytes from the recording and compares every hash, then the AIR's hash (bytes
   from stage A's chained replay are not in the recording: cannot check);
4. replays the witness threadgroup(s) with the Lean evaluator under each fill of the bytes the
   recording does not give, and requires the same kind, AIR line, thread(s) and fact
   ([lean.md](lean.md#what-lean-decides)).

| Verdict | Exit | Meaning |
|---|---|---|
| verified | 0 | every check passed |
| refuted | 1 | a check of the fact or the re-run failed: a bug in AIRLean (report it with the certificate), or a finding that needs other threadgroups to run first |
| cannot check | 3 | the recording, the launch, the input bytes or the AIR differ (another toolchain or library), or the replay cannot decide the finding (a construct or value it does not model, a limit; [SUSPECT by design](#suspect-by-design)) |

Without a current Lean binary (`airlean setup --lean`) `airlean verify` stops with exit 4.

## Fuzzer CONFIRMED conditions

All of the following must hold:

1. The error is at least 10x the tolerance, or a special value, index or exact value differs.
   The tolerance holds for any summation order and accumulator width
   ([Tolerances](#tolerances-of-the-numeric-oracles)).
2. The case reproduces 3 out of 3 times, before and after minimisation.
3. The same library's CPU backend passes with the same dtype. One exception (half-precision
   arbitration): on an exact design (`Case.exact_ref`) in float16 or bfloat16, when a stall
   design shows that the CPU backend accumulates the op in half precision
   (`triage.cpu_half_accumulates`), the library's float32 CPU path on the same values must
   pass instead.
4. The generated stand-alone repro script also reproduces in a **fresh process**.

If GPU and CPU agree with each other and differ only from the reference, the difference is
treated as a convention and dropped. Undocumented tie-breaking (when `tie_documented` is not set)
and fully-masked-row conventions are never promoted to CONFIRMED. The gate is decided by
`verdictcheck` (`observed` `fuzz`) and each element by `lake exe airlean-bin fuzzcheck`, which holds the
GPU's value to the proved bound (`lean/AIRLean/Fuzz/Check.lean`, [lean.md](lean.md)).

The boundary engine's row-replication oracle (`--oracle boundary`, kind `boundary-rows`)
has its own conditions: rows of the replicated output are wrong against the float64
reference of the small case (or the GPU raises a library-internal error), the largest smaller
replication count that ran is right, the CPU backend at the same count is right, and a second
fresh process gives the same first wrong row (the same error). A documented size check or an
out-of-memory error at the limit is `rejected-at-limit`, not a finding.

## Tolerances of the numeric oracles

The value-checking oracles (the fuzzer, stage D, the ggml audit) report a wrong value only
beyond a tolerance. Their assumptions:

| Assumption | Where |
|---|---|
| **Input-dtype rounding.** The float64 reference is computed from the inputs as the library received them, already rounded to their dtype; a second reference with flushed subnormal inputs is accepted too (Apple GPUs flush float32 and bfloat16 subnormals), and an error up to the smallest normal number is tolerated for those dtypes | `airlean/fuzz/core.py` `compute_refs`, `airlean/fuzz/tolerance.py` |
| **Error bounds hold for any implementation.** Each op's bound B allows any summation order and any accumulator at least as wide as the **input** dtype (unit roundoff `u` of the input dtype, `airlean/fuzz/opbase.py` `acc_u`), e.g. `(n+2) u sum\|x\|` for a sum, 16 ulp for library math functions. The bounds are proved in Lean and generated from it (`airlean/fuzz/bounds_gen.py`; `lean/AIRLean/Fuzz/Bounds.lean`, [lean.md](lean.md)) | each op module's docstring under `airlean/fuzz/` |
| **Default precision.** The bounds assume the libraries' default float precision. Fuzz workers drop `MLX_ENABLE_TF32`, `PYTORCH_MPS_FAST_MATH` and `TORCH_ALLOW_TF32_CUBLAS_OVERRIDE` from their environment (`airlean/fuzz/driver.py` `PRECISION_ENV`); a run under such settings is not judged by these bounds | `airlean/fuzz/driver.py` |
| **The margin.** A value mismatch is a candidate only when `\|got - ref\| / B >= 10` (`MARGIN`); special values (NaN, infinity, sign of infinity), indices, integers and unwritten outputs are compared exactly | `airlean/fuzz/tolerance.py` |
| **Half precision makes some bounds vacuous.** With the input dtype's `u` (2^-11 for float16, 2^-8 for bfloat16) and a margin of 10, 10x the bound reaches the size of the correct result at these sizes, so an output of 0, or a sum that drops terms, is not a candidate there; only special values, indices and unwritten outputs are still caught. float16 / bfloat16: `sum`, `mean`, `cumsum` from n = 203 / 24 terms (`10 (n+2) u >= 1`); `matmul` from K = 203 / 24; `softmax` from n = 185 / 6 (`10 (n+20) u >= 1`); `rms_norm` from n = 396 / 38; `scaled_dot_product_attention` from at most 189 / 10 keys. float32 sums would need n >= 1,677,720, above the generator's largest reduction. Such bugs are left to the metamorphic relations and to exact designs | `airlean/fuzz/tolerance.py` `MARGIN`, `airlean/fuzz/dtypes.py` `u`, the bound functions in `airlean/fuzz/ops_reduce.py`, `airlean/fuzz/ops_linalg.py`, `airlean/fuzz/ops_nn.py` |
| **Exact references for integer data.** For `sum`, `cumsum`, `matmul` and `addmm` (metamorphic class `intify`), a quarter of the fuzz cases get small-integer data whose partial sums, in any order, fit the input dtype's significand (`metamorphic.intify`; addmm only with alpha, beta in {0, ±2^k}). Their float64 reference is then exact and representable, and every float output is also compared bit for bit with it (`Case.exact_ref`, `core.exact_outputs`; kind `exact`). This closes the half-precision gap above for those cases | `airlean/fuzz/runner.py` `make_case`, `airlean/fuzz/core.py` |
| **Special values at structural positions.** `--oracle special` places one NaN, ±inf, -0 or subnormal at the first, last, SIMD or tile boundary, or middle position of the op's axis and judges the case like `diff`, with documented NaN/Inf conventions decided in Lean (`lean/AIRLean/Fuzz/SpecialVal.lean`). Undocumented or library-varying conventions stay `unchecked`; ops whose `OpSpec.nan_semantics` is `unspecified` get SOFT `semantics` instead of value mismatches on NaN inputs | `airlean/fuzz/gen.py` `place_special`, `airlean/fuzz/core.py` `evaluate`, `lean/AIRLean/Fuzz/SpecialVal.lean` |
| **Determinism.** `--oracle determinism` runs each case 3 times on the GPU and compares the outputs bit for bit (NaN payloads aside; ops with documented atomic float accumulation skipped). A difference is SUSPECT `nondeterminism`, never CONFIRMED: a race needs the recorder (stages A and B) | `airlean/fuzz/runner.py` `nondeterminism` |
| **Most ops have only the float64 oracle.** For most fuzz ops no metamorphic relation decides on its own, so their GPU result is judged only against the float64 reference (`metamorphic.annotate(ops.registry())` lists the relations of each op). The CPU backend is not a second oracle: it must pass the same bound before a mismatch is CONFIRMED, which filters out reference and bound errors but finds nothing by itself | `airlean/fuzz/metamorphic.py` (`OP_RELS`, `FAMILY_RELS`, `resolve_cls`) |
| **Stage D (GPU against the Lean evaluator).** Bytes the AIR determines exactly are compared bit for bit. Bytes that depend on approximate operations get `max(16 x the Monte-Carlo spread over 3 perturbed runs, 8 ulp, 2^-6 relative)`; mismatches there are SUSPECT | `airlean/gpu/diffexec.py` (`tol_spread`, `tol_ulps`, `tol_rel`) |
| **ggml audit.** The NMSE thresholds of llama.cpp's own `test-backend-ops`, per op (for example 5e-4 for matmul, copies and convolutions, 1e-7 by default) | `airlean/targets/ggml_audit/classify.py` |

A bound that is too tight would produce a false CONFIRMED; the margin, the 3/3 reproduction and
the CPU cross-check guard against that. A bound that is too loose hides bugs.

## False-positive reports

A CONFIRMED or DEFINITE finding that is not a real bug breaks AIRLean's first rule, so reports
of one (the "False positive" issue template, label `false-positive`) come before other work.
AIRLean is maintained on a best-effort basis; the aim is to acknowledge such a report within 7
days. Once the false positive is reproduced from the printed finding, the library version and
the reporter's script:

1. **Demote it within the release.** If the fix is not ready within 14 days, a patch release
   puts the finding's kind (or its producer, `details["source"]`) back into the preview table,
   so its findings print as SUSPECT. Demotion is per kind or producer, never per kernel or
   library.
2. **Fix the cause** in the evaluator or the tiering rules, never by filtering one kernel name.
3. **Keep it fixed:** a row in [BUGS.md](../BUGS.md) section C and a regression test in
   `tests/sem/test_regression_fp.py`. A demoted kind leaves the preview table again by the rule of
   the [Preview gate](#preview-gate-findingsgate_preview).

Do not attach raw recordings: they contain buffer contents
([SECURITY.md](../.github/SECURITY.md#threat-model)). Instead, run `airlean report-fp REC.jsonl --fingerprint ID`
to produce a redacted, minimized repro bundle alongside a path-free environment summary and
pre-filled `ISSUE.md`, and review `bundle/buffers/` before attaching. A report that cannot be
reproduced gets the `needs-repro` label.

## Confirming a new finding

1. **User-level repro:** check that the public API shows a symptom (wrong values, a neighbouring
   array overwritten, nondeterminism, a large slowdown) in a fresh process (`airlean/dev/repro_*.py`).
   Undefined behaviour that is certain but has no symptom should be noted as "silent".
2. **Latest release:** install the latest release into a separate venv and run the same repro.
3. **Fixed-kernel comparison:** replay the same recording with the fixed kernel (HEAD, or the
   upstream patch applied to the sources) and check that the finding disappears
   (`airlean dev regress --fixed-air head`, `airlean dev upstream-check`). If it does not, it is a
   false positive or a different bug. If the kernel signature changed, say that the comparison
   is not possible.
4. **Upstream search:** search issues and pull requests to see whether it is already known.
5. **Root cause:** match the recorded arguments (e.g. `bias_stride = 0`) against the kernel
   source and write down the root cause.
6. Once the bug is public upstream (`.github/CONTRIBUTING.md`, "Publishing a bug"; until then keep it in
   `AIRLEAN_PRIVATE_BUGS`), add it to [BUGS.md](../BUGS.md); if a sanitizer stage found it, add a
   fixture to `tests/targets/test_regression_known.py`.
