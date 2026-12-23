# Hardware probes

Small Metal programs that measure what the Metal specification leaves open on the GPU at hand:
the behaviour that AIRLean's evaluator and finding rules rely on or compare against. Each MEASURED row of [docs/apple-gpu.md](../../docs/apple-gpu.md) names the probe that
measured it; this folder holds the probes and the committed result of the last full run,
`results.json` (Apple M4 Pro, macOS 27.2; the machine block `_machine` says which).

## What the probes measure

| Module (`probes/`) | Result keys | What |
|---|---|---|
| `execution.py` | `execution.*` | SIMD width, lock-step execution, forward progress of spin-waits, partial threadgroups, exited threads at barriers, barrier divergence |
| `memory.py`, `sync.py` | `memory.*` | memory-model litmus tests on device memory (message passing, store buffering, read-read coherence, threadgroup barriers and device writes); device-wide synchronisation patterns of `tests/kernels/sem_sync.metal` with and without the needed ordering |
| `oob.py` | `oob.no_validation`, `oob.shader_validation`, `oob.unbound_buffer` | what out-of-bounds accesses and unbound buffers do, with and without the shader validation layer, and the initial contents of threadgroup and thread-private memory |
| `fp.py`, `hwmodels.py` | `fp.*` | rounding of arithmetic in fp32 / fp16 / bf16, FMA contraction, denormal flushing, NaN propagation, `fract`/`mix` sign edge cases, math-function accuracy in ulps, conversions; `hwmodels.py` writes `fp.half_math_exhaustive` and `fp.rcp_model` via `run_probes.py` (while `ties`, `simd_sums`, `half_div`, and `math32` are imported and invoked directly) |
| `packed.py` | `packed.*` | macOS 27 packed FP8 (`E4M3FN`/`E5M2`), FP4 (`E2M1`), `UE8M0` MX scale pack/unpack/decode rules, and MX `matmul2d` scaling/accumulation/NaN behaviour |
| `intrinsics.py` | `intrinsics` | dot-product FMA chains (`dot_fma_chain`), `nextafter` bit semantics, the constant-zero `mad_sat` anomaly, non-trapping integer division/remainder by zero, 8x8 `simdgroup_matrix` MAC, and `simdgroup_barrier` visibility/exited-lane safety |
| `atomics.py` | `atomics`, `atomics.misaligned_validation`, `atomics.float_cmpxchg` | float atomic add, float compare-exchange bit semantics, 64-bit atomics, misaligned atomic and plain accesses |
| `limits.py` | `limits` | device and pipeline limits, threadgroup memory size, grids of more than 2^32 threads |
| `tensor.py` | `tensor` | Metal 4 `matmul2d` and `convolution2d` fragment layout and numerics, plus portable NAX (Apple10/Apple11) layout probes (`exact_types` is a subkey returned by `tensor.py:run_all()`, absent from committed `results.json`); also runnable directly as a CLI |
| `anomalies.py` | `anomalies` | back-end compilations whose GPU result differs from what the AIR says (for example a uniform float -> bfloat conversion compiled as float -> half) |
| `driver_bugs.py` | `driver_bugs` | Metal compiler and driver regression probes |
| `hazards.py` | `hazards.*` | which host-side constructs order two dispatches (encoders, command buffers, queues, blits, indirect command buffers, Metal 4 barriers/fences), launch limits, what a wild device store reports |
| `perf.py` | `perf.*` | GPU time against the lane stride of device and threadgroup loads (the performance channel's calibration) |
| `misaligned_merged_loads.py` | (none; prints its result) | misaligned merged `dot4` loads probe; run it directly |

`harness.py` is a small PyObjC Metal harness: it compiles MSL source, binds numpy arrays as
buffers and dispatches once. `run_isolated` runs one probe function in a fresh process, so that
a GPU fault or hang in one group cannot affect another; the out-of-bounds and misalignment
groups run there under the shader validation layer.

## Running them

They need a Metal device and the repository's virtual environment (numpy and PyObjC):

```bash
.venv/bin/python eval/research/run_probes.py                     # every probe, about 5-10 minutes
.venv/bin/python eval/research/run_probes.py fp execution.lockstep   # a module or a result key
.venv/bin/python eval/research/run_probes.py --compare --fast    # drift check against committed baseline
.venv/bin/python eval/research/run_probes.py --compare --baseline FILE
.venv/bin/python eval/research/probes/tensor.py --nax [-o FILE]  # portable NAX probes (--dry-run, --force, --only {coop,conv2d}, --full-dump)
```

`PROBES` in `run_probes.py` lists every result key with its module, function, arguments,
whether it runs under validation, and its timeout (note: `execution.lockstep_shapes` and
`hazards.ordering_blits` are defined in `run_probes.py` and run on demand, not yet in the committed
`results.json` snapshot; `exact_types` is a subkey returned by `tensor.py:run_all()`, also absent
from committed `results.json`). A full run writes a new `results.json`; a
run of selected probes updates their keys in the existing file and keeps the others. `--compare`
compares a fresh run against the committed baseline (`--baseline FILE` overrides; `--fast`
selects the quick drift subset used by `scripts/scheduled.py`). Every
entry records its run time (`_elapsed_s`), and the file records the machine and the date.
On another chip or macOS version, a full run compared with the committed file shows which
measured facts still hold there ([docs/compat.md](../../docs/compat.md) lists the tested builds).

## Who reads `results.json`

The analysis pipeline does not read `results.json` at run time (only
`eval/research/run_probes.py --compare`, `scripts/hw_profile.py --from-results FILE`, and tests
such as `tests/lean/test_assumptions.py`,
`tests/cli/test_hw_profiles.py`, `tests/core/test_bug_audit_air_hw.py`, `tests/core/test_hw_drift.py`,
and `tests/sem/test_packed_probes.py` read it;
`airlean doctor --probes` runs live checks from `airlean/gpu/canary.py` and
`eval/research/probes/packed.py`): the values the code
relies on are constants in `airlean/hazard/assumptions.py`, each with the `results.json` key it came
from and the section of docs/apple-gpu.md that explains it. The file is evidence, and it is
checked:

- `tests/lean/test_assumptions.py` (fast suite) fails when an entry of `airlean/hazard/assumptions.py`
  names a `results.json` key that does not exist, or a docs/apple-gpu.md section that does not
  exist, and when a module redefines one of the registered constants.
- `tests/fixtures/validation_messages.json` quotes real shader-validation messages, two of them
  from the `oob.shader_validation` result; `tests/recorder/test_dedupe_validation.py` checks that each
  maps to its finding kind.
- `tests/hazard/test_hazard.py` calls `hazards._one` (a GPU test) to check
  `OBSERVED_UNORDERED` in `airlean/hazard/races.py` on the GPU at hand.
