"""Check a fix for the dynamic-shape argmax tie bug: make the two-argument simd_argmax/simd_argmin
in c10/metal/reduction_utils.h return the smallest index among the lanes that hold the winning
value, instead of the index of the lowest such lane.

The patched header is inlined into every Metal library Inductor compiles in this process (in
place of `#include <c10/metal/reduction_utils.h>`), then repro.py's cases are rerun.
Exit status 0 when every case matches the CPU.
"""
import os
import re
import sys
import tempfile

os.environ["TORCHINDUCTOR_CACHE_DIR"] = tempfile.mkdtemp(prefix="inductor_cache_")

import torch  # noqa: E402
import torch._inductor.runtime.runtime_utils as ru  # noqa: E402

print("torch", torch.__version__)
hdr_path = os.path.join(os.path.dirname(torch.__file__), "include", "c10", "metal", "reduction_utils.h")
hdr = open(hdr_path).read()

FIXED = r"""
template <typename ARG_T, typename IDX_T>
inline c10::metal::pair<ARG_T, IDX_T> simd_arg{op}(ARG_T val, IDX_T idx_val) {{
  auto rc = simd_arg{op}(val);
  // Several lanes can hold the winning value; return the smallest index among them, so the
  // result is the first occurrence whatever order the threads visited the elements in.
  const ARG_T best = simd_broadcast(val, rc.second);
  const bool tie = (val == best) || (val != val && best != best);
  const IDX_T cand = tie ? idx_val : ::metal::numeric_limits<IDX_T>::max();
  return {{rc.first, simd_min(cand)}};
}}
"""
n_sub = 0
for op in ("max", "min"):
    pat = re.compile(
        r"template <typename ARG_T, typename IDX_T>\s*inline c10::metal::pair<ARG_T, IDX_T> "
        rf"simd_arg{op}\(ARG_T val, IDX_T idx_val\) \{{.*?\n\}}\n", re.S)
    hdr, n = pat.subn(lambda m: FIXED.format(op=op), hdr)
    n_sub += n
assert n_sub == 2, n_sub
hdr = hdr.replace("#pragma once", "")

orig = ru.compile_mps_shader


def patched(source):
    return orig(source.replace("#include <c10/metal/reduction_utils.h>", hdr))


if not os.environ.get("NO_PATCH"):  # NO_PATCH=1 runs the same cases unpatched
    ru.compile_mps_shader = patched

ok = True
EOS = 2
g = torch.Generator().manual_seed(0)
ids = torch.randint(3, 1000, (4, 3000), generator=g)
for row, positions in enumerate(([7, 1030], [100, 1124, 2500], [1500, 2600], [0, 1024])):
    ids[row, positions] = EOS
first_eos = lambda t: (t == EOS).int().argmax(-1)  # noqa: E731
comp = torch.compile(first_eos, dynamic=True)(ids.to("mps")).cpu()
print("first EOS (dynamic=True), patched:", comp.tolist(), "CPU:", first_eos(ids).tolist())
ok &= torch.equal(comp, first_eos(ids))
torch._dynamo.reset()

x = torch.zeros(3, 2000)
x[:, 5] = 1.0
x[:, 1024] = 1.0
xn = torch.randn(3, 2500, generator=g)
xn[:, [9, 1030]] = float("nan")
xr = torch.randint(0, 4, (5, 3333), generator=g).float()  # many ties
for name, fn in (("argmax", lambda a: a.argmax(-1)), ("argmin", lambda a: (-a).argmin(-1)),
                 ("max(dim).indices", lambda a: torch.max(a, -1).indices)):
    for label, t in (("ties", x), ("nan", xn), ("random ties", xr)):
        for dyn in (False, True):
            comp = torch.compile(fn, dynamic=dyn)(t.to("mps")).cpu()
            good = torch.equal(comp, fn(t))
            ok &= good
            print(f"{name} {label} dynamic={dyn}: {'ok' if good else 'WRONG ' + str(comp.tolist()[:5])}")
            torch._dynamo.reset()
print("FIX OK" if ok else "FIX FAILED")
sys.exit(0 if ok else 1)
