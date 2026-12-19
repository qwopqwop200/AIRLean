"""Independent, minimal reproductions of NEW / unfixed bug candidates.

Written by hand from the fuzzer's minimised cases, without the fuzzer's machinery, and run in a
fresh process per library version. Reference: float64 numpy (and the library's own CPU backend).

usage: airlean dev repro candidates [--mlx PY ...] [--torch PY ...]   (default: this interpreter)
"""
from __future__ import annotations

import json
import subprocess
import sys
import textwrap

C: dict = {}


def cand(name, lib, desc):
    def deco(code):
        C[name] = (lib, desc, textwrap.dedent(code))
        return code
    return deco


cand("torch_shift_ge_width", "torch", "bitwise shifts by >= bit width on MPS")("""
import torch, json
a = torch.tensor([-12, 5, 1872830138], dtype=torch.int32); s = torch.tensor([32, 40, 33], dtype=torch.int32)
r_cpu, l_cpu = (a >> s), (a << s)
r_mps, l_mps = (a.to('mps') >> s.to('mps')).cpu(), (a.to('mps') << s.to('mps')).cpu()
bad = (not torch.equal(r_cpu, r_mps)) or (not torch.equal(l_cpu, l_mps))
print(json.dumps({"reproduced": bad, "evidence": f">>: cpu {r_cpu.tolist()} mps {r_mps.tolist()}; <<: cpu {l_cpu.tolist()} mps {l_mps.tolist()}"}))
""")

cand("torch_vector_norm_inf_nan", "torch", "vector_norm(ord=inf) ignores NaN on MPS")("""
import torch, json, math
x = torch.tensor([1.5, float('nan'), -0.5, 0.25])
c = torch.linalg.vector_norm(x, ord=float('inf')).item()
m = torch.linalg.vector_norm(x.to('mps'), ord=float('inf')).item()
print(json.dumps({"reproduced": math.isnan(c) and not math.isnan(m), "evidence": f"cpu {c} mps {m}"}))
""")


def _with_bugdb(c: dict) -> dict:
    """`c` with the candidates kept in bug folders (repro_candidates.py CANDIDATES: (position, name,
    lib, description, code); airlean/engine/bugdb.py) put in at their positions."""
    from airlean.engine import bugdb
    items = list(c.items())
    for pos, name, lib, desc, code in sorted(bugdb.items("repro_candidates", "CANDIDATES"), key=lambda e: e[0]):
        items.insert(pos, (name, (lib, desc, textwrap.dedent(code))))
    return dict(items)


C = _with_bugdb(C)


def run(name, py, timeout=600):
    lib, desc, code = C[name]
    try:
        p = subprocess.run([py, "-c", code], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "ERROR", "timeout"
    line = next((l for l in reversed(p.stdout.splitlines()) if l.startswith("{")), None)
    if not line:
        return "ERROR", (p.stderr or p.stdout)[-300:].replace("\n", " ")
    r = json.loads(line)
    return ("REPRODUCED" if r["reproduced"] else "NOT-REPRODUCED"), r["evidence"]


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--mlx", action="append", default=[])
    ap.add_argument("--torch", action="append", default=[])
    a = ap.parse_args()
    envs = {"mlx": a.mlx or [sys.executable], "torch": a.torch or [sys.executable]}
    for name, (lib, desc, _) in C.items():
        for py in envs[lib]:
            v = subprocess.run([py, "-c", f"import {'mlx.core as m' if lib == 'mlx' else 'torch as m'}; print(m.__version__)"],
                               capture_output=True, text=True).stdout.strip()
            verdict, ev = run(name, py)
            print(f"{verdict:15s} {name:34s} {lib} {v:8s} {ev[:230]}", flush=True)


if __name__ == "__main__":
    main()
