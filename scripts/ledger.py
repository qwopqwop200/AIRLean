#!/usr/bin/env python3
"""Real-recording ledger: verdicts of the tool on a fixed set of real inference
runs, kept in tests/golden/ledger.json. Every verdict-changing step runs it before and after.

    python scripts/ledger.py [NAME ...] [--update] [--models DIR] [--max-load L]

Recordings (RUNS): small inference programs on the bench's library versions: a tiny Llama-style
model generating tokens in MLX (float16 and 4-bit weights), the same in PyTorch MPS, a small CNN
in PyTorch MPS, and llama.cpp `llama-completion` on stories15M q4_0 (the model of
airlean/targets/ggml.py). Weights are random with fixed seeds; no download is needed except the
GGUF file.

Each run is recorded into a temporary directory and analysed as `airlean check` does (stages A
and B, then the inter-dispatch checks), with one analysis process and stage B without the
time-adaptive extra threadgroups (`golden_cases.fixed_sampling`), so verdicts do not depend on
machine speed. Only the summary is kept, per run:

  launches          launch signatures given to stage B (`dispatches`: all recorded)
  analysed_share    share of those launches stage B analysed (not unsupported, not failed)
  exact_input_share share of those launches whose inputs were all exact (recorded or rebuilt)
  time_limited      launches that reached the stage-B time limit (their verdicts can vary)
  counts            CONFIRMED/DEFINITE findings per "tier kind"
  findings          those findings as (kind, tier, kernel, line), so a diff names what changed

Without --update the ledger is compared with the committed file and the differences are
printed. Exit 1 when the ledger differs, 4 when a run failed, else 0. --update rewrites the
entries of the runs given (default all).
"""
from __future__ import annotations

import argparse
import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO), str(REPO / "tests")]

import golden_cases as G  # noqa: E402

from airlean.engine import loadwait  # noqa: E402

LEDGER = G.GOLDEN / "ledger.json"
SEM_TIME_LIMIT = 60.0   # the `check` default

MLX_LM = """
import mlx.core as mx
mx.random.seed(0)
V, D, H, L, F = 256, 64, 4, 2, 128
def w(*s):
    return (mx.random.normal(s) * 0.05).astype(mx.float16)
def q(m):   # 4-bit affine, as mlx-lm stores weights
    return mx.quantize(m, group_size=32, bits=4)
emb = w(V, D)
layers = [dict(n1=mx.ones((D,), mx.float16), n2=mx.ones((D,), mx.float16), qkv=q(w(3 * D, D)),
               o=w(D, D), up=q(w(2 * F, D)), down=w(D, F)) for _ in range(L)]
def qmm(x, m):
    return mx.quantized_matmul(x, *m, transpose=True, group_size=32, bits=4)
def step(tok, cache, off):
    x = emb[tok][None]
    for i, p in enumerate(layers):
        h = mx.fast.rms_norm(x, p["n1"], 1e-5)
        qkv = qmm(h, p["qkv"]).reshape(1, -1, 3, H, D // H).transpose(2, 0, 3, 1, 4)
        qh, k, v = (mx.fast.rope(t, D // H, traditional=False, base=1e4, scale=1.0, offset=off)
                    if j < 2 else t for j, t in enumerate(qkv))
        if cache[i] is not None:
            k, v = mx.concatenate([cache[i][0], k], 2), mx.concatenate([cache[i][1], v], 2)
        cache[i] = (k, v)
        a = mx.fast.scaled_dot_product_attention(qh, k, v, scale=(D // H) ** -0.5,
                                                 mask="causal" if qh.shape[2] > 1 else None)
        x = x + a.transpose(0, 2, 1, 3).reshape(1, -1, D) @ p["o"].T
        g, u = mx.split(qmm(mx.fast.rms_norm(x, p["n2"], 1e-5), p["up"]), 2, axis=-1)
        x = x + (g * mx.sigmoid(g) * u) @ p["down"].T
    return mx.softmax((x[:, -1] @ emb.T).astype(mx.float32), axis=-1)
cache, toks = [None] * L, mx.array([1, 17, 42, 99, 7])
probs = step(toks, cache, 0)
out = []
for n in range(8):
    t = mx.argmax(probs, axis=-1)
    out.append(t.item())
    probs = step(t, cache, len(toks) + n)
print(out)
"""

TORCH_LM = """
import torch
import torch.nn.functional as Fn
torch.manual_seed(0)
dev, dt = "mps", torch.float16
V, D, H, L, F = 256, 64, 4, 2, 128
def w(*s):
    return (torch.randn(*s) * 0.05).to(dev, dt)
emb = w(V, D)
layers = [dict(qkv=w(3 * D, D), o=w(D, D), up=w(F, D), down=w(D, F)) for _ in range(L)]
@torch.no_grad()
def logits(toks):
    x = emb[toks][None]
    n = x.shape[1]
    for p in layers:
        h = Fn.layer_norm(x, (D,))
        q, k, v = (h @ p["qkv"].T).view(1, n, 3, H, D // H).permute(2, 0, 3, 1, 4)
        a = Fn.scaled_dot_product_attention(q, k, v, is_causal=True)
        x = x + a.transpose(1, 2).reshape(1, n, D) @ p["o"].T
        x = x + Fn.gelu(Fn.layer_norm(x, (D,)) @ p["up"].T) @ p["down"].T
    return (x[0, -1] @ emb.T).float()
toks = torch.tensor([1, 17, 42, 99, 7], device=dev)
for _ in range(8):
    toks = torch.cat([toks, logits(toks).softmax(-1).argmax()[None]])
print(toks.tolist())
"""

TORCH_CNN = """
import torch
import torch.nn as nn
torch.manual_seed(0)
def block(i, o):
    return [nn.Conv2d(i, o, 3, padding=1), nn.BatchNorm2d(o), nn.ReLU(), nn.MaxPool2d(2)]
net = nn.Sequential(*block(3, 16), *block(16, 32), nn.Conv2d(32, 32, 3, groups=4, padding=1),
                    nn.AdaptiveAvgPool2d(1), nn.Flatten(), nn.Linear(32, 10)).to("mps").eval()
with torch.no_grad():
    p = net(torch.randn(4, 3, 32, 32, device="mps")).softmax(-1)
print(p.argmax(-1).tolist())
"""

LLAMA_ARGS = ["-ngl", "99", "-no-cnv", "--no-warmup", "-t", "1", "--seed", "1", "--temp", "0",
              "-p", "Once upon a time", "-n", "4"]

# name -> (bench venv key, Python program; or "llama" for llama-completion)
RUNS = {
    "mlx_tiny_lm_q4": ("mlx0325", MLX_LM),
    "torch_tiny_lm_f16": ("torch215", TORCH_LM),
    "torch_cnn": ("torch215", TORCH_CNN),
    "llama_s15m_q4_0": ("ggml", "llama"),
}


def _peak_rss_mb() -> float:
    self_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    scale = 1024 * 1024 if sys.platform == "darwin" else 1024
    return round(max(self_rss, child_rss) / scale, 1)


def throughput_metrics(steps: int, launches: int, analyze_s: float,
                       plain_s: float, record_s: float, peak_rss_mb: float) -> dict:
    return {
        "steps_per_s": round(steps / analyze_s, 1) if analyze_s > 0 else 0.0,
        "launches_per_s": round(launches / analyze_s, 2) if analyze_s > 0 else 0.0,
        "record_overhead_x": round(record_s / plain_s, 2) if plain_s > 0 else 0.0,
        "peak_rss_mb": round(peak_rss_mb, 1),
    }


def run(name: str, models: Path, work: Path) -> dict:
    """Record run `name` into `work`, analyse it and return its ledger entry."""
    from airlean import hazard
    from airlean.analyze import analyze_dispatches
    from airlean.dev import bench
    from airlean.record.recorder import record
    from airlean.targets.driver import uniquify_kernel_names
    venv, prog = RUNS[name]
    rec = work / f"{name}.jsonl"
    if prog == "llama":
        binary = Path(bench.GGML_SRC) / "build" / "bin" / "llama-completion"
        cmd = [str(binary), "-m", str(models / "stories15M-q4_0.gguf")] + LLAMA_ARGS
        lib_env = {"DYLD_LIBRARY_PATH": str(binary.parent)}
        t0 = time.monotonic()
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                       timeout=600, env={**os.environ, **lib_env})
        plain_s = time.monotonic() - t0
        t0 = time.monotonic()
        ds = record(cmd, rec, snapshot=True, check=True, timeout=600, env=lib_env)
        record_s = time.monotonic() - t0
    else:
        t0 = time.monotonic()
        subprocess.run([str(bench.VENVS[venv]), "-c", prog], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600)
        plain_s = time.monotonic() - t0
        t0 = time.monotonic()
        ds = record(prog, rec, snapshot=True, python=bench.VENVS[venv], check=True, timeout=600)
        record_s = time.monotonic() - t0
    uniquify_kernel_names(ds)
    reps = []
    t0 = time.monotonic()
    a = analyze_dispatches(ds, gpu=True, sem=True, repeats=3, sem_time_limit=SEM_TIME_LIMIT,
                           workers=1, gpu_workers=1, progress=lambda i, n, r: reps.append(r))
    hazard.merge_into(a, rec)
    analyze_s = time.monotonic() - t0
    n = len(reps)
    steps = sum(getattr(r, "steps", 0) or 0 for r in reps)
    analysed = [r for r in reps if not (r.unsupported or r.error)]
    bugs = a.bugs()
    return {"library": bench.LIBVER[venv], "dispatches": len(ds), "launches": n,
            "analysed_share": round(len(analysed) / n, 3) if n else 0.0,
            "exact_input_share": round(sum(bool(r.inputs_exact) for r in reps) / n, 3) if n else 0.0,
            "time_limited": sum(getattr(r, "elapsed", 0.0) >= SEM_TIME_LIMIT for r in reps),
            "throughput": throughput_metrics(steps, n, analyze_s, plain_s, record_s, _peak_rss_mb()),
            "lean_cannot_check": dict(sorted(a.coverage.lean_cannot_check.items())),
            "lean_no_checker": dict(sorted(a.coverage.lean_no_checker.items())),
            "disagreements": a.disagreements,
            "counts": dict(sorted(Counter(f"{f.tier} {f.kind}" for f in bugs).items())),
            "findings": G._sorted(bugs)}


def diff(old: dict, new: dict) -> list[str]:
    """Differences per run: changed numbers, then each CONFIRMED/DEFINITE finding gone (-) or new (+)."""
    out = []
    for name in sorted(set(old) | set(new)):
        a, b = old.get(name), new.get(name)
        if a is None or b is None:
            out.append(f"{name}: {'new' if a is None else 'missing'}")
            continue
        out += [f"{name}: {k} {a.get(k)!r} -> {b.get(k)!r}" for k in sorted(set(a) | set(b))
                if k not in ("findings", "counts", "throughput") and a.get(k) != b.get(k)]
        ca = Counter(G._fmt(f) for f in a.get("findings", ()))
        cb = Counter(G._fmt(f) for f in b.get("findings", ()))
        for s in sorted(ca - cb):
            out.extend([f"{name}: - {s}"] * (ca[s] - cb[s]))
        for s in sorted(cb - ca):
            out.extend([f"{name}: + {s}"] * (cb[s] - ca[s]))
    return out


def main(argv=None) -> int:
    from airlean.paths import OUT
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("names", nargs="*", help=f"runs (default all): {', '.join(RUNS)}")
    ap.add_argument("--update", action="store_true", help="rewrite the ledger entries of these runs")
    ap.add_argument("--models", default=str(OUT / "targets" / "llamacpp" / "models"),
                    help="directory with stories15M-q4_0.gguf")
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    a = ap.parse_args(argv)
    loadwait.set_limit(a.max_load)
    bad = [n for n in a.names if n not in RUNS]
    if bad:
        ap.error(f"unknown run(s) {', '.join(bad)}; valid: {', '.join(RUNS)}")
    G.fixed_sampling()
    old = json.loads(LEDGER.read_text())["runs"] if LEDGER.exists() else {}
    new, failed = {}, []
    for name in a.names or list(RUNS):
        loadwait.wait()
        work = Path(tempfile.mkdtemp(prefix="airlean-ledger-"))
        t0 = time.time()
        try:
            new[name] = run(name, Path(a.models), work)
            print(f"{name}: {json.dumps({k: v for k, v in new[name].items() if k != 'findings'})} "
                  f"({time.time() - t0:.0f} s)", flush=True)
        except Exception as e:  # noqa: BLE001 - reported; the other runs go on
            failed.append(name)
            print(f"{name}: FAILED: {type(e).__name__}: {str(e)[-400:]}", flush=True)
        finally:
            shutil.rmtree(work, ignore_errors=True)   # keep only the summary
    changes = diff({k: v for k, v in old.items() if k in new}, new)
    print("\n".join(changes) or "no difference from the committed ledger")
    if a.update:
        LEDGER.write_text(json.dumps({"runs": dict(sorted((old | new).items()))}, indent=1) + "\n")
        print(f"wrote {os.path.relpath(LEDGER, REPO)}")
    return 1 if changes and not a.update else 4 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
