#!/usr/bin/env python3
"""Large-size (2^27 rows / 2^31 elements) tests, each in a fresh subprocess.

  python scripts/fuzz_large.py --lib mlx [--tests name1,name2] [--python /path/to/other/venv/python]

A test is CONFIRMED-failing if it fails 3/3 on the GPU and passes on the CPU backend.
Appends results to out/results/fuzz/large_<lib><tag>.jsonl.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)


def one(py, lib, name, dev):
    code = ("import sys, json; sys.path.insert(0, %r); from airlean.fuzz.large import run_test; "
            "ok, d, t = run_test(%r, %r, %r); print('RESULT ' + json.dumps([ok, d, t]))") % (ROOT, lib, name, dev)
    try:
        r = subprocess.run([py, "-c", code], capture_output=True, text=True, timeout=1800)
    except subprocess.TimeoutExpired:
        return None, "timeout", 1800, -1
    for line in r.stdout.splitlines():
        if line.startswith("RESULT "):
            ok, d, t = json.loads(line[7:])
            return ok, d, t, r.returncode
    return None, f"process died rc={r.returncode}: {(r.stderr or '')[-400:]}", 0, r.returncode


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True, choices=["mlx", "torch"])
    ap.add_argument("--tests", default="")
    ap.add_argument("--python", default=sys.executable)
    ap.add_argument("--tag", default="")
    ap.add_argument("--reps", type=int, default=3)
    a = ap.parse_args()
    from airlean.fuzz.large import MLX_TESTS, TORCH_TESTS
    names = [t for t in a.tests.split(",") if t] or list((MLX_TESTS if a.lib == "mlx" else TORCH_TESTS).keys())
    ver = subprocess.run([a.python, "-c", "import mlx.core as m; print('mlx', m.__version__)" if a.lib == "mlx"
                          else "import torch; print('torch', torch.__version__)"], capture_output=True, text=True).stdout.strip()
    from airlean.paths import results
    os.makedirs(results("fuzz"), exist_ok=True)
    out = str(results("fuzz", f"large_{a.lib}{a.tag}.jsonl"))
    for name in names:
        gpu = [one(a.python, a.lib, name, "gpu") for _ in range(1)]
        if gpu[0][0] is False:
            gpu += [one(a.python, a.lib, name, "gpu") for _ in range(a.reps - 1)]
        cpu = one(a.python, a.lib, name, "cpu")
        fails = sum(1 for g in gpu if g[0] is False)
        if fails == a.reps and cpu[0] is True:
            tier = "confirmed"
        elif fails or any(g[0] is None for g in gpu):
            tier = "suspect"
        else:
            tier = "pass"
        rec = {"test": name, "lib": a.lib, "version": ver, "tier": tier, "gpu": [g[:2] for g in gpu], "cpu": cpu[:2],
               "seconds": [g[2] for g in gpu] + [cpu[2]], "time": time.strftime("%Y-%m-%d %H:%M:%S")}
        print(json.dumps(rec), flush=True)
        with open(out, "a") as f:
            f.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
