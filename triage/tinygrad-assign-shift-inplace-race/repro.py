"""tinygrad 0.14.0: `a.assign(a.pad(((1, 0),))[:N])` (shift right by one) runs in place, so each
element is read by one thread and written by another with no ordering: a data race on the GPU.

    python repro.py      # exit status (airlean/repro/contract.py): 1 if a wrong result shows

With NOOPT=1 (one element per thread) about one run in four gives wrong elements on an M4 Pro:
element i receives a[i-2], the value its left neighbour had already written. The default opts
generate the same in-place read-before-write across threads (AIRLean reports DEFINITE races in
both); wrong values were not seen with them in 50 runs.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

np = need("numpy")
tinygrad = need("tinygrad")
from tinygrad import Context, Device, Tensor  # noqa: E402

if Device.DEFAULT != "METAL":
    cannot_run(f"default tinygrad device is {Device.DEFAULT}, not METAL")
from importlib.metadata import version  # noqa: E402
print("tinygrad", version("tinygrad"), tinygrad.__file__)

N, RUNS = 1 << 22, 40
a0 = np.arange(N, dtype=np.int32)
ref = np.concatenate([[0], a0[:-1]]).astype(np.int32)
bad_runs, first = 0, None
for r in range(RUNS):
    a = Tensor(a0).realize()
    with Context(NOOPT=1):
        a.assign(a.pad(((1, 0),))[:N]).realize()
    got = a.numpy()
    wrong = np.flatnonzero(got != ref)
    if wrong.size:
        bad_runs += 1
        if first is None:
            i = int(wrong[0])
            first = f"run {r}: {wrong.size} wrong, a[{i}] = {int(got[i])} (expected {int(ref[i])})"
print(f"{bad_runs} of {RUNS} runs wrong" + (f"; first: {first}" if first else ""))
reproduced(bad_runs > 0, observed=f"{bad_runs} of {RUNS} runs gave wrong elements" + (f" ({first})" if first else ""),
           expected="a[i] = i - 1 for i > 0 and a[0] = 0 in every run")
