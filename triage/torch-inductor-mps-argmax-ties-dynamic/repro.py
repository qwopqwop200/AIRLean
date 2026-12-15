"""torch.compile on MPS with dynamic shapes: argmax/argmin/max(dim) over more than 1024 elements
do not return the first maximal index when the maximum occurs more than once.

torch.argmax documents that "the indices of the first maximal value are returned". A common use is
finding the first position of a token: (ids == eos).int().argmax(-1). With dynamic=True (or
after automatic dynamic shapes kicks in on the second sequence length) the compiled MPS kernel
returns a later position.

Run: python repro.py  (fresh Inductor cache in a temp dir; exit status: airlean/repro/contract.py,
1 if the bug shows)
"""
import os
import pathlib
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

os.environ["TORCHINDUCTOR_CACHE_DIR"] = tempfile.mkdtemp(prefix="inductor_cache_")

torch = need("torch")

print("torch", torch.__version__)
EOS = 2
g = torch.Generator().manual_seed(0)
ids = torch.randint(3, 1000, (4, 3000), generator=g)
for row, positions in enumerate(([7, 1030], [100, 1124, 2500], [1500, 2600], [0, 1024])):
    ids[row, positions] = EOS


def first_eos(t):
    return (t == EOS).int().argmax(-1)


bad = False
seen = ""
for dynamic in (False, True):
    comp = torch.compile(first_eos, dynamic=dynamic)(ids.to("mps")).cpu()
    eager = first_eos(ids.to("mps")).cpu()
    cpu = first_eos(ids)
    print(f"first EOS position, dynamic={dynamic}: compiled MPS {comp.tolist()}, "
          f"eager MPS {eager.tolist()}, CPU {cpu.tolist()}")
    if dynamic:
        seen = f"compiled MPS (dynamic=True) {comp.tolist()}, eager MPS {eager.tolist()}"
        ref = cpu.tolist()
    if dynamic and not torch.equal(comp, cpu) and torch.equal(eager, cpu):
        bad = True
    torch._dynamo.reset()

# Plain torch.compile (no dynamic=...): the second sequence length recompiles with a dynamic
# length (automatic dynamic shapes), and from then on the first EOS is wrong.
f = torch.compile(first_eos)
for n in (3000, 3100):
    t = torch.full((1, n), 5)
    t[0, [7, 1030]] = EOS
    print(f"plain torch.compile, length {n}: compiled MPS {f(t.to('mps')).cpu().tolist()}, CPU {first_eos(t).tolist()}")
torch._dynamo.reset()

# The same for float argmax / argmin / max(dim) with tied maxima.
x = torch.zeros(3, 2000)
x[:, 5] = 1.0
x[:, 1024] = 1.0
for name, fn in (("argmax", lambda a: a.argmax(-1)),
                 ("argmin", lambda a: (-a).argmin(-1)),
                 ("max(dim).indices", lambda a: torch.max(a, -1).indices)):
    comp = torch.compile(fn, dynamic=True)(x.to("mps")).cpu()
    print(f"{name} of a row with maxima at 5 and 1024 (dynamic=True): compiled MPS {comp.tolist()}, "
          f"CPU {fn(x).tolist()}")
    torch._dynamo.reset()

reproduced(bad, observed=f"first EOS positions: {seen}", expected=f"{ref} (CPU, the first maximal index)")
