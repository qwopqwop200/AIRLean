"""Scripted evaluation of airlean.symb (see docs/symbolic.md).

    python -m airlean.symb.evaluate known [--budget 60]
        known MLX bugs: buggy AIR (shipped mlx.metallib) vs fixed AIR (out/air/mlx-head/ll)
    python -m airlean.symb.evaluate fp [--n 200] [--big] [--file out/recordings/suite/mlx/test_ops.jsonl]
        false-positive check over clean recorded dispatches (streamed, deduplicated by
        kernel + launch); any DEFINITE finding is cross-checked with a full concrete run and
        the GPU under shader validation
    python -m airlean.symb.evaluate sizes
        symbolic-size mode: MLX layer_norm (#4772) and tests/kernels/symb_overflow.metal
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import statistics
import sys
import time
from airlean.paths import REPO, find_recording

KNOWN = [  # (bug id, recording, kernel prefix)
    ("FFT #4740", "fft_partial_threadgroup", "rader_fft"),
    ("strided scan #4430", "cumsum_sliced_axis", "strided_scan"),
    ("conv1d #4750", "conv1d_large_filter_input_grad", "implicit_gemm_conv_2d"),
    ("conv2d #4653", "conv2d_partial_out_channels", "implicit_gemm_conv_2d"),
    ("layer_norm #4772", "layer_norm_short_rows", "layer_norm"),
]


def _kernel_of_line(line):
    i = line.find('"kernel":')
    return line[i + 9:i + 300].lstrip(' "').split('"')[0] if i >= 0 else ""


def stream(path, prefix=None):
    from airlean.dispatch import Dispatch
    from airlean.pipeline import launch_signature
    seen = set()
    with open(path) as f:
        for line in f:
            if prefix and not _kernel_of_line(line).startswith(prefix):
                continue
            d = Dispatch.from_json(line)
            sig = launch_signature(d)
            if sig in seen:
                continue
            seen.add(sig)
            yield d, line


def known(budget):
    from airlean.paths import mlx_air_dir
    from airlean.pipeline import AirIndex, ll_for_dispatch
    from . import check_all_threads
    head = AirIndex([mlx_air_dir("head")])
    rows = []
    for bug, rec, prefix in KNOWN:
        p = find_recording("regress", "mlx", f"{rec}.jsonl")
        if not p.exists():
            print(f"{bug}: recording missing")
            continue
        for d, _ in stream(p, prefix):
            for which in ("buggy", "fixed"):
                ll = ll_for_dispatch(d, None)[0] if which == "buggy" else head.find(d.kernel)
                if ll is None:
                    print(f"{bug:18s} {which}: no AIR")
                    continue
                t = time.time()
                r = check_all_threads(ll, d, budget_s=budget, use_cache=False)
                el = time.time() - t
                defs = [(f.kind, f.line, tuple(f.details.get("witness_tg", ())),
                         f.details.get("in_concrete_sample")) for f in r.definite()]
                rows.append(dict(bug=bug, which=which, kernel=d.kernel, grid=list(d.grid),
                                 tpt=list(d.threads_per_threadgroup), verdict=r.verdict,
                                 time=round(el, 1), definite=defs,
                                 incomplete=r.stats.get("incomplete_reasons")))
                print(f"{bug:18s} {which:5s} grid={tuple(d.grid)} tpt={tuple(d.threads_per_threadgroup)} "
                      f"{r.verdict:21s} {el:6.1f}s {defs} {r.stats.get('incomplete_reasons') or ''}",
                      flush=True)
    return rows


def _fp_one(line):
    from airlean.dispatch import Dispatch
    from airlean.pipeline import ll_for_dispatch
    from . import check_all_threads
    d = Dispatch.from_json(line)
    tpg = d.threadgroups_per_grid()
    rec = dict(kernel=d.kernel, grid=list(d.grid), tpt=list(d.threads_per_threadgroup),
               tgs=tpg[0] * tpg[1] * tpg[2])
    t = time.time()
    try:
        ll, how = ll_for_dispatch(d, None)
        if ll is None:
            rec.update(verdict="no-air", why=how)
            return rec
        r = check_all_threads(ll, d, budget_s=30)
        rec.update(verdict=r.verdict, incomplete=r.stats.get("incomplete_reasons"),
                   findings=[dict(kind=f.kind, tier=f.tier, line=f.line,
                                  tg=f.details.get("witness_tg"),
                                  reason=f.details.get("reason", "")[:200])
                             for f in r.findings])
        if r.definite():
            rec["line"] = line          # keep for the cross-check
    except Exception as e:  # noqa: BLE001
        rec.update(verdict="error", why=f"{type(e).__name__}: {e}"[:300])
    rec["time"] = round(time.time() - t, 2)
    return rec


def fp(path, n, big, per_kernel=2, workers=None):
    import concurrent.futures as cf
    import multiprocessing as mp
    import os
    workers = min(8, os.cpu_count() or 1) if workers is None else max(1, int(workers))
    per = collections.Counter()
    lines = []
    for d, line in stream(path):
        tpg = d.threadgroups_per_grid()
        if big and tpg[0] * tpg[1] * tpg[2] <= 64:
            continue
        if per[d.kernel] >= per_kernel:
            continue
        per[d.kernel] += 1
        lines.append(line)
        if len(lines) >= n:
            break
    print(f"selected {len(lines)} launches of {len(per)} kernels", flush=True)
    with cf.ProcessPoolExecutor(workers, mp_context=mp.get_context("spawn")) as ex:
        recs = list(ex.map(_fp_one, lines))
    c = collections.Counter(r["verdict"] for r in recs)
    times = [r["time"] for r in recs if "time" in r]
    print("verdicts:", dict(c))
    if times:
        print(f"time per launch: mean {statistics.mean(times):.2f}s median "
              f"{statistics.median(times):.2f}s max {max(times):.1f}s")
    reasons = collections.Counter()
    for r in recs:
        if r["verdict"] == "incomplete":
            for k in (r.get("incomplete") or {"unconfirmed candidates": 1}):
                reasons[k.split(":")[0][:50]] += 1
    print("incomplete reasons:", dict(reasons))
    defs = [r for r in recs if any(f["tier"] == "definite" for f in r.get("findings", []))]
    print(f"launches with DEFINITE findings: {len(defs)}")
    for r in defs:
        _crosscheck(r)
    return recs


def _crosscheck(rec):
    """A DEFINITE symbolic finding must also be shown by the concrete interpreter (on its
    witness threadgroup, Lean's finder: by construction) and, for memory errors, by GPU validation."""
    from airlean.dispatch import Dispatch
    from airlean.gpu.runner import run_on_gpu
    from airlean.pipeline import ll_for_dispatch
    from airlean.leanstageb import run_dispatch
    d = Dispatch.from_json(rec["line"])
    ll, _ = ll_for_dispatch(d, None)
    for f in rec["findings"]:
        if f["tier"] != "definite":
            continue
        c = run_dispatch(str(ll), d, tg_sample=[tuple(f["tg"])])
        conc = any(g.tier == "definite" and g.kind == f["kind"] and g.line == f["line"]
                   for g in c.findings)
        if os.environ.get("AIRLEAN_NO_GPU"):
            print(f"  {d.kernel} {f['kind']}@{f['line']} tg={f['tg']}: concrete={conc} gpu=skipped (AIRLEAN_NO_GPU)")
            continue
        g = run_on_gpu(d, validation=True)
        print(f"  {d.kernel} {f['kind']}@{f['line']} tg={f['tg']}: concrete={conc} "
              f"gpu={g.status} {g.validation_messages[:1]}")


def sizes():
    import numpy as np
    from airlean.air.compile import compile_metal
    from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
    from airlean.paths import mlx_air_dir
    from airlean.pipeline import AirIndex, ll_for_dispatch
    from . import bv, check_symbolic_sizes
    # ---- 32-bit index overflow kernels
    ll = str(compile_metal(REPO / "tests" / "kernels" / "symb_overflow.metal"))

    def bb(i, arr):
        b = np.ascontiguousarray(arr).tobytes()
        return BufferBinding(i, len(b), data=b, data_valid=True)

    def resample(k):
        return Dispatch(kernel=k, dispatch_kind="threads", grid=(1000, 1, 1),
                        threads_per_threadgroup=(256, 1, 1),
                        buffers=[bb(0, np.arange(1000, dtype=np.float32)),
                                 bb(1, np.zeros(1000, np.float32))],
                        bytes_args=[BytesBinding(2, np.uint32(1000).tobytes()),
                                    BytesBinding(3, np.uint32(1000).tobytes())])
    sym = {"nin": ("bytes", 2, 0, 32), "nout": ("bytes", 3, 0, 32), "G": ("grid", 0),
           "lin": ("buffer_length", 0), "lout": ("buffer_length", 1)}

    def pre(V):
        return bv.And(bv.UGE(V["nin"], 1), bv.ULE(V["nin"], 1 << 20), bv.UGE(V["nout"], 1),
                      bv.ULE(V["nout"], 1 << 20), V["G"] == V["nout"],
                      V["lin"] == 4 * V["nin"], V["lout"] == 4 * V["nout"])
    for k in ("resample_u32", "resample_i32", "resample_u64"):
        t = time.time()
        r = check_symbolic_sizes(ll, resample(k), sym, pre)
        print(f"{k:14s} {r.verdict:21s} {time.time() - t:6.1f}s",
              [(f.kind, f.line, f.details.get("symbolic_values")) for f in r.definite()], flush=True)
    # ---- MLX layer_norm single-row (#4772): n = axis_size, tg = 32*ceil(ceil(n/8)/32)
    p = find_recording("regress", "mlx", "layer_norm_short_rows.jsonl")
    if not p.exists():
        return
    d = next(d for d, _ in stream(p, "layer_normfloat16"))
    lsym = {"n": ("bytes", 5, 0, 32), "T": ("tptg", 0), "G": ("grid", 0),
            "lx": ("buffer_length", 0), "lw": ("buffer_length", 1),
            "lb": ("buffer_length", 2), "lo": ("buffer_length", 3)}

    def lpre(V):
        n, T, G = V["n"], V["T"], V["G"]
        rows = bv.BitVec("rows", 64)
        return bv.And(bv.UGE(n, 1), bv.ULE(n, 6656),
                      T == 32 * bv.UDiv(bv.UDiv(n + 7, 8) + 31, 32),
                      bv.UGE(rows, 1), bv.ULE(rows, 4), G == rows * T,
                      V["lx"] == 2 * rows * n, V["lo"] == 2 * rows * n,
                      V["lw"] == 2 * n, V["lb"] == 2 * n)
    head = AirIndex([mlx_air_dir("head")])
    for which in ("buggy", "fixed"):
        ll2 = ll_for_dispatch(d, None)[0] if which == "buggy" else head.find(d.kernel)
        t = time.time()
        r = check_symbolic_sizes(ll2, d, lsym, lpre, budget_s=600)
        print(f"layer_norm {which:5s} {r.verdict:21s} {time.time() - t:6.1f}s shapes="
              f"{r.stats.get('shapes_explored')}/{r.stats.get('launch_shapes')}",
              [(f.kind, f.line, f.details.get("symbolic_values")) for f in r.definite()],
              r.stats.get("incomplete_reasons"), flush=True)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m airlean.symb.evaluate")
    sub = ap.add_subparsers(dest="cmd", required=True)
    k = sub.add_parser("known")
    k.add_argument("--budget", type=float, default=60)
    f = sub.add_parser("fp")
    f.add_argument("--n", type=int, default=200)
    f.add_argument("--big", action="store_true", help="only launches with > 64 threadgroups")
    f.add_argument("--file", default=str(find_recording("suite", "mlx", "test_ops.jsonl")))
    f.add_argument("--out", default=None, help="write per-launch records (JSONL)")
    sub.add_parser("sizes")
    a = ap.parse_args(argv)
    if a.cmd == "known":
        known(a.budget)
    elif a.cmd == "fp":
        recs = fp(a.file, a.n, a.big)
        if a.out:
            with open(a.out, "w") as fo:
                for r in recs:
                    r.pop("line", None)
                    fo.write(json.dumps(r) + "\n")
    else:
        sizes()
    return 0


if __name__ == "__main__":
    sys.exit(main())
