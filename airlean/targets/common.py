"""Helpers shared by the case-list target modules (inductor, mlx_jit); they run inside
the recorded process, so they import nothing heavy."""
from __future__ import annotations

import argparse
import ctypes
import json
import sys
import time
import traceback
import zlib
from pathlib import Path

_mark_fn = None


def mark(label: str) -> None:
    """Tell the recorder (if loaded) that the dispatches from here on belong to `label`."""
    global _mark_fn
    if _mark_fn is None:
        try:
            _mark_fn = ctypes.CDLL(None).mtlrec_mark
        except AttributeError:
            _mark_fn = False
    if _mark_fn:
        _mark_fn(label.encode())


def case_seed(cid: str) -> int:
    return zlib.crc32(cid.encode()) & 0x7FFFFFFF


def short_error(e: BaseException) -> str:
    msg = f"{type(e).__name__}: {e}"
    errs = [ln.strip() for ln in msg.splitlines() if "error:" in ln]
    head = msg.splitlines()[0] if msg else ""
    return (head[:300] + (" | " + " | ".join(errs[:3]) if errs else ""))[:800]


def parser() -> argparse.ArgumentParser:
    """The command line of a case-list module (airlean/targets/driver.py passes these flags)."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--chunk", type=int, default=0)
    ap.add_argument("--nchunks", type=int, default=1)
    ap.add_argument("--out", default="-")
    ap.add_argument("--only", default="", help="comma-separated substrings a case id must all contain")
    ap.add_argument("--exact-case", default="", help="run only the case with this exact id")
    ap.add_argument("--device", choices=("gpu", "cpu"), default="gpu",
                    help="run cases on GPU (default) or CPU (for triage verification)")
    ap.add_argument("--repeat", type=int, default=1, help="repeat each selected case N times")
    ap.add_argument("--list", action="store_true", help="print the chunk's case ids and exit")
    return ap


def select(ap: argparse.ArgumentParser, a, cases: list) -> list:
    """The (case id, spec) pairs of chunk a.chunk of a.nchunks among those --only/--exact-case
    matches; a usage error (exit 2) when a filter matches no case, so a typo does not give an
    empty run."""
    if getattr(a, "exact_case", ""):
        cs = [c for c in cases if c[0] == a.exact_case]
        if not cs:
            ap.error(f"no case id equals {a.exact_case!r}")
        return cs
    parts = [o for o in a.only.split(",") if o]
    cs = [c for c in cases if all(o in c[0] for o in parts)]
    if parts and not cs:
        ap.error(f"no case id contains {' and '.join(map(repr, parts))}")
    return cs[a.chunk::a.nchunks]


def list_cases(mine: list) -> int:
    for cid, _ in mine:
        print(cid)
    print(len(mine), "cases", file=sys.stderr)
    return 0


def run_chunk(a, mine: list, run, extra: dict | None = None) -> int:
    """run(cid, spec) -> result dict for every case, after marking it for the recorder; one JSON
    line per case ({"case", "seed", **extra, **result}) to a.out ('-': stdout). An exception is
    that case's result, with status 'error'."""
    fh = sys.stdout if a.out == "-" else open(a.out, "w")
    reps = max(1, int(getattr(a, "repeat", 1)))
    t0 = time.time()
    for cid, spec in mine:
        for _ in range(reps):
            mark(cid)
            try:
                r = run(cid, spec)
            except Exception as e:  # noqa: BLE001 - the case's result
                r = {"status": "error", "error": short_error(e), "tb": traceback.format_exc()[-600:]}
            fh.write(json.dumps({"case": cid, "seed": case_seed(cid), **(extra or {}), **r}, default=str) + "\n")
            fh.flush()
    print(f"{len(mine)} cases in {time.time() - t0:.0f}s", file=sys.stderr)
    return 0


def analyze_target_recording(
    rec_path: str | Path,
    *,
    classify_fn,
    uniquify_fn=None,
    extra_fields_fn=None,
    gpu: bool = True,
    sem: bool = True,
    gpu_workers: int = 2,
    workers: int = 2,
) -> dict:
    """Run `airlean.analyze.run_pipeline` on a target recording and build its summary dict."""
    from collections import Counter

    from airlean import analyze
    from airlean.record import reader as recording

    from ..errors import exit_code

    ds = list(recording.iter_dispatches(rec_path))
    if uniquify_fn is not None:
        uniquify_fn(ds)
    fams = Counter(classify_fn(d.kernel) for d in ds)
    res = analyze.run_pipeline(
        ds,
        rec_path,
        analyze.Options(gpu=gpu, sem=sem, gpu_workers=gpu_workers, workers=workers, diffexec_sample=0),
    )
    out = {
        "recording": str(rec_path),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
    }
    if extra_fields_fn is not None:
        out.update(extra_fields_fn(ds))
    out.update({
        "families": dict(sorted(fams.items())),
        "findings": [
            {
                "kind": f.kind,
                "tier": f.tier,
                "kernel": f.kernel,
                "family": classify_fn(f.kernel),
                "message": f.message,
                "details": f.details,
            }
            for f in res.findings
        ],
        "coverage": {
            "launches": res.coverage.launches,
            "full": res.coverage.full,
            "not_analysed": dict(res.coverage.not_analysed),
        },
        "exit_code": exit_code(res.findings, res.status),
    })
    return out
