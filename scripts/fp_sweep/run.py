#!/usr/bin/env python3
"""False-positive sweep: run `airlean check --json` with its
default settings on small real workloads and summarise coverage, findings, time and peak RSS.

    python scripts/fp_sweep/run.py [NAME ...] [--out DIR] [--max-load L]

Workloads (`WORKLOADS`): the programs next to this script on the bench's MLX and PyTorch
interpreters (airlean.dev.bench.VENVS), and llama.cpp `llama-completion` runs of
airlean/targets/ggml.py (binary under airlean.paths.ggml_src(), models under
<OUT>/targets/llamacpp/models). Each run is
timed with `/usr/bin/time -l`; its peak RSS is the largest single process of the run (`check`,
its workers or the recorded program). Recordings are deleted by `check` itself; DIR keeps the
findings documents and `sweep.jsonl` (one line per workload, with every CONFIRMED/DEFINITE
finding). Prints one Markdown table row per workload. Exit 1 when a run has a CONFIRMED or
DEFINITE finding, 4 when a run failed (no findings document, or a `check` exit of 3 or 4: the run
is not trustworthy or the tool failed), else 0.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO))

from airlean.dev import bench  # noqa: E402
from airlean.engine import loadwait  # noqa: E402
from airlean.paths import OUT, ggml_src  # noqa: E402
from airlean.targets import ggml  # noqa: E402

# name -> (bench venv key, program file next to this script, or a llama-completion run name)
WORKLOADS = {
    "mlx_lm-0.32.5": ("mlx0325", "mlx_lm.py"),
    "mlx_ops-0.32.5": ("mlx0325", "mlx_ops.py"),
    "mlx_train-0.32.5": ("mlx0325", "mlx_train.py"),
    "mlx_lm-0.32.4": ("mlx0324", "mlx_lm.py"),
    "mlx_ops-0.32.4": ("mlx0324", "mlx_ops.py"),
    "mlx_train-0.32.4": ("mlx0324", "mlx_train.py"),
    "torch_train-2.15": ("torch215", "torch_train.py"),
    "torch_ops-2.15": ("torch215", "torch_ops.py"),
    "torch_compile-2.15": ("torch215", "torch_compile.py"),
    "torch_train-2.9.1": ("torch291", "torch_train.py"),
    "torch_ops-2.9.1": ("torch291", "torch_ops.py"),
    "llama_s15m_q8_0": ("ggml", "s15m_q8_0"),
    "llama_s260k_f32": ("ggml", "s260k_f32"),
    "llama_s260k_f32_long_fa": ("ggml", "s260k_f32_long_fa"),
}
BAD = ("confirmed", "definite")


def command(venv: str, prog: str) -> list:
    if venv == "ggml":
        return ggml._cmd(ggml_src() / "build" / "bin", OUT / "targets" / "llamacpp" / "models", prog)
    return [bench.VENVS[venv], str(HERE / prog)]


def run(name: str, out: Path) -> dict:
    venv, prog = WORKLOADS[name]
    doc = out / f"{name}.json"
    argv = ["/usr/bin/time", "-l", sys.executable, "-m", "airlean.cli", "check", "-q",
            "--json", str(doc), "--", *command(venv, prog)]
    env = dict(os.environ, PYTHONPATH=str(REPO))
    if venv == "ggml":
        env["DYLD_LIBRARY_PATH"] = str(ggml_src() / "build" / "bin")
    t0 = time.time()
    p = subprocess.run(argv, env=env, capture_output=True, text=True)
    wall = time.time() - t0
    rss = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
    row = {"name": name, "library": bench.LIBVER[venv], "exit": p.returncode, "wall_s": round(wall),
           "peak_rss_mb": round(int(rss.group(1)) / 2**20) if rss else None}
    if not doc.exists():
        return row | {"error": p.stderr[-2000:]}
    d = json.loads(doc.read_text())
    c = d["coverage"]
    n = c["launches"]
    not_analysed = sum(c["not_analysed"].values())
    tiers = Counter(f["tier"] for f in d["findings"])
    return row | {
        "launches": n,
        "analysed_share": round((n - not_analysed) / n, 3) if n else 0.0,
        "exact_share": round(c["full"] / n, 3) if n else 0.0,
        "sampled": len(c["sampled"]), "time_limited": len(c["time_limited"]),
        "generated_inputs": c["generated_inputs"], "represented": c["represented"],
        "not_analysed": c["not_analysed"],
        "counts": {t: tiers.get(t, 0) for t in ("confirmed", "definite", "suspect")},
        "findings": [{k: f.get(k) for k in ("kind", "tier", "kernel", "message", "line", "address")}
                     for f in d["findings"] if f["tier"] in BAD]}


def table_row(r: dict) -> str:
    if "launches" not in r:
        return f"| {r['name']} | {r['library']} | failed (exit {r['exit']}) | | | | | | | |"
    k = r["counts"]
    name = r["name"] + (f" (check exit {r['exit']})" if r["exit"] not in (0, 1) else "")
    return (f"| {name} | {r['library']} | {r['launches']} | {r['analysed_share']:.0%} | "
            f"{r['exact_share']:.0%} | {k['confirmed']} | {k['definite']} | {k['suspect']} | "
            f"{r['wall_s']} s | {r['peak_rss_mb']} MB |")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("names", nargs="*", help=f"workloads (default all): {', '.join(WORKLOADS)}")
    ap.add_argument("--out", help="folder for the findings documents (default: a new temporary one)")
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    a = ap.parse_args(argv)
    loadwait.set_limit(a.max_load)
    bad = [n for n in a.names if n not in WORKLOADS]
    if bad:
        ap.error(f"unknown workload(s) {', '.join(bad)}; valid: {', '.join(WORKLOADS)}")
    out = Path(a.out) if a.out else Path(tempfile.mkdtemp(prefix="airlean-fpsweep-"))
    out.mkdir(parents=True, exist_ok=True)
    print("| workload | library | launches | analysed | exact inputs | CONFIRMED | DEFINITE | SUSPECT "
          "| time | peak RSS |\n|---|---|---|---|---|---|---|---|---|---|", flush=True)
    rows = []
    for name in a.names or list(WORKLOADS):
        loadwait.wait()
        rows.append(run(name, out))
        with open(out / "sweep.jsonl", "a") as fh:
            fh.write(json.dumps(rows[-1]) + "\n")
        print(table_row(rows[-1]), flush=True)
    print(f"findings documents and sweep.jsonl: {out}")
    failed = any("launches" not in r or r["exit"] not in (0, 1) for r in rows)
    return 4 if failed else 1 if any(r["findings"] for r in rows) else 0


if __name__ == "__main__":
    sys.exit(main())
