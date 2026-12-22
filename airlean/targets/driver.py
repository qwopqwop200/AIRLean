"""Record and analyse a target's workloads chunk by chunk.

    python -m airlean.targets.driver inductor --python out/venvs/torch215/bin/python \
        --chunks 16 --parallel 4 [--only softmax] [--no-analyze] [--functional-only]

For every chunk i:
  out/targets/<target>/<tag>/rec/chunk<i>.jsonl       recording (+ .meta.jsonl with case marks)
  out/targets/<target>/<tag>/func/chunk<i>.jsonl      functional results (one line per case)
  out/targets/<target>/<tag>/findings/chunk<i>.jsonl  sanitizer findings (all tiers)
and summary.json over all chunks. A finding's `dispatch_origin` is "<case id> #<seq>".

By default only runtime-compiled kernels (Dispatch.source, i.e. code the target generated) are
analysed; --all-kernels also analyses the library's precompiled kernels.

Exit status (`exit_status`): 1 with a CONFIRMED/DEFINITE finding in summary.json, 4
when a chunk could not be recorded or analysed, 3 when a recorded program failed, else 0.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from ..paths import OUT

MODULES = {
    "inductor": "airlean.targets.inductor",
    "mlx_jit": "airlean.targets.mlx_jit",
    "tinygrad": "airlean.targets.tinygrad",
}


def chunk_paths(root: Path, i: int) -> dict:
    return {"rec": root / "rec" / f"chunk{i}.jsonl", "func": root / "func" / f"chunk{i}.jsonl",
            "find": root / "findings" / f"chunk{i}.jsonl"}


def case_of_seq(marks: dict) -> Callable[[tuple], str]:
    """Dispatch.key() -> case id using the recorder marks (label -> key of the first dispatch
    after the mark, recorder.marks): the last mark of the dispatch's process image before it."""
    items = sorted((k, lab) for lab, k in marks.items())

    def f(key: tuple) -> str:
        cur = "?"
        for k, lab in items:
            if k[:2] == key[:2] and k <= key:
                cur = lab
        return cur
    return f


def record_chunk(module: str, python: str, root: Path, i: int, n: int, only: str,
                 snapshot_max: int, timeout: float, functional_only: bool) -> dict:
    import subprocess
    p = chunk_paths(root, i)
    for k in ("rec", "func"):
        p[k].parent.mkdir(parents=True, exist_ok=True)
    argv = [python, "-m", module, "--chunk", str(i), "--nchunks", str(n), "--out", str(p["func"])]
    if only:
        argv += ["--only", only]
    t0 = time.time()
    from ..paths import REPO  # the target venv need not have airlean installed
    if functional_only:
        import os
        env = dict(os.environ, PYTHONPATH=str(REPO))
        try:
            r = subprocess.run(argv, env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"chunk": i, "error": f"timeout after {timeout:g}s", "program_ok": False, "rc": -999,
                    "secs": time.time() - t0}
        return {"chunk": i, "program_ok": r.returncode == 0, "rc": r.returncode, "secs": time.time() - t0,
                "stderr": r.stderr[-800:]}
    from ..record.recorder import record
    try:
        ds = record(argv, p["rec"], snapshot=True, snapshot_max=snapshot_max, timeout=timeout,
                    check=False, env={"PYTHONPATH": str(REPO)})
        st = record.last_status
        return {"chunk": i, "dispatches": len(ds), "program_ok": st.ok(), "program": st.describe(),
                "secs": time.time() - t0, "stderr": record.last_stderr[-800:]}
    except Exception as e:  # noqa: BLE001
        return {"chunk": i, "error": f"{type(e).__name__}: {e}"[:2000], "secs": time.time() - t0}


def uniquify_kernel_names(ds: list) -> int:
    """Give runtime-compiled kernels that share an entry-point name but differ in source a
    unique name (Inductor names every graph's kernels generated_kernel_0, _1, ... again).

    The analysis deduplicates launches by (kernel name, launch shape, arguments) and findings by
    (kind, kernel name, .ll line) -- the source text is not part of either key -- so without this
    different kernels with the same name and launch shape are analysed only once. The rename is
    a whole-identifier substitution in the MSL source, so the compiled code is unchanged."""
    import hashlib
    import re
    by_name: dict = {}
    for d in ds:
        if d.source:
            by_name.setdefault(d.kernel, set()).add(hashlib.sha1(d.source.encode()).hexdigest()[:10])
    n = 0
    for d in ds:
        if d.source and len(by_name.get(d.kernel, ())) > 1:
            h = hashlib.sha1(d.source.encode()).hexdigest()[:10]
            new = f"{d.kernel}__{h}"
            pat = re.compile(r"\b" + re.escape(d.kernel) + r"\b")
            if pat.search(d.source):
                d.extra.setdefault("original_source", d.source)
                d.extra.setdefault("original_kernel", d.kernel)
                d.source = pat.sub(new, d.source)
                d.kernel = new
                n += 1
    return n


def synthetic_msl_dispatch(msl_source: str, rec_path: Path, *, entry: str | None, fallback: str,
                           grid: tuple[int, int, int], tg: tuple[int, int, int],
                           buffer_lengths: tuple[int, ...], scale: float) -> Path:
    """Write a 1-dispatch recording of a translated MSL compute shader: kernel `entry`, else the
    source's first `kernel void` (`fallback` without one), each buffer filled with float32
    (i + 1) * scale."""
    import re
    import struct

    from ..dispatch import BufferBinding, Dispatch

    m = re.search(r"\bkernel\s+void\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", msl_source)
    kernel = entry or (m.group(1) if m else fallback)
    buffers = []
    for idx, nbytes in enumerate(buffer_lengths):
        n_f32 = max(1, nbytes // 4)
        payload = struct.pack(f"<{n_f32}f", *[float(i + 1) * scale for i in range(n_f32)])[:nbytes]
        buffers.append(BufferBinding(idx, nbytes, buffer_id=f"0x{idx + 1:x}", alloc_length=nbytes,
                                     data=payload, data_valid=True))
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    rec_path.write_text(
        Dispatch(kernel=kernel, seq=0, pid=1, library_kind="source", source=msl_source, dispatch_kind="threads",
                 grid=grid, threads_per_threadgroup=tg, buffers=buffers).to_json() + "\n",
        encoding="utf-8",
    )
    return rec_path


def analyze_chunk(root: Path, i: int, all_kernels: bool, workers: int, repeats: int,
                  sem_time_limit: float) -> dict:
    from ..analyze import Options, run_pipeline
    from ..dispatch import load_jsonl
    from ..record.recorder import marks
    p = chunk_paths(root, i)
    if not p["rec"].exists():
        return {"chunk": i, "error": "no recording"}
    ds = load_jsonl(str(p["rec"]))
    which = case_of_seq(marks(p["rec"]))
    for d in ds:
        d.origin = f"{which(d.key())} #{d.seq}"
    sel = ds if all_kernels else [d for d in ds if d.source]
    renamed = uniquify_kernel_names(sel)
    t0 = time.time()
    a = run_pipeline(ds, p["rec"], Options(repeats=repeats, workers=workers, sem_time_limit=sem_time_limit,
                                           only=None if all_kernels else {d.key() for d in sel}))
    p["find"].parent.mkdir(parents=True, exist_ok=True)
    with open(p["find"], "w") as fh:
        for f in a.findings:
            fh.write(json.dumps(f.to_dict(), default=str) + "\n")
    return {"chunk": i, "dispatches": len(ds), "analysed": len(sel), "renamed": renamed,
            "kernels": len({(d.kernel, hash(d.source)) for d in sel}),
            "stats": dict(a.stats), "not_analysed": Counter(r for _, r in a.not_analysed).most_common(8),
            "tiers": Counter(f.tier for f in a.findings), "secs": time.time() - t0}


def summarize(root: Path, n: int) -> dict:
    func = Counter()
    bad = []
    find = Counter()
    bugs = []
    for i in range(n):
        p = chunk_paths(root, i)
        if p["func"].exists():
            for line in p["func"].read_text().splitlines():
                if not line.strip():
                    continue
                r = json.loads(line)
                func[r["status"]] += 1
                if r["status"] not in ("ok", "skip"):
                    bad.append(r)
        if p["find"].exists():
            for line in p["find"].read_text().splitlines():
                if not line.strip():
                    continue
                f = json.loads(line)
                find[f["tier"]] += 1
                if f["tier"].lower() in ("confirmed", "definite"):
                    bugs.append(f)
    s = {"functional": dict(func), "functional_non_ok": bad, "findings": dict(find),
         "bugs": bugs}
    (root / "summary.json").write_text(json.dumps(s, indent=1, default=str))
    return s


def exit_status(rows: list, bugs: int) -> int:
    """Decision D1 for a target run from its record / analyse rows: 1 with a CONFIRMED/DEFINITE
    finding, 4 when a row has an `error` (recording or analysis failed), 3 when a recorded program
    failed (`program_ok` false), else 0."""
    from ..errors import FINDINGS, RunStatus, exit_code
    if bugs:
        return FINDINGS
    return exit_code((), RunStatus(tool_failures=[r["error"] for r in rows if "error" in r],
                                   untrusted=[str(r) for r in rows if r.get("program_ok") is False]))


def log_row(log: Path, kind: str, r: dict, width: int) -> None:
    print(json.dumps(r, default=str)[:width], flush=True)
    with open(log, "a") as fh:
        fh.write(json.dumps({kind: r}, default=str) + "\n")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("target", choices=sorted(MODULES))
    ap.add_argument("--python", default=sys.executable)
    ap.add_argument("--tag", default="latest")
    ap.add_argument("--chunks", type=int, default=8)
    ap.add_argument("--parallel", type=int, default=4)
    ap.add_argument("--only", default="")
    ap.add_argument("--select", default="", help="comma-separated chunk indices to run")
    ap.add_argument("--no-record", action="store_true", help="reuse existing recordings")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--functional-only", action="store_true", help="run cases without recorder")
    ap.add_argument("--triage", action="store_true",
                    help="run functional mismatch/error candidates through the fuzz triage gate")
    ap.add_argument("--all-kernels", action="store_true")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--sem-time-limit", type=float, default=60)
    ap.add_argument("--snapshot-max", type=int, default=8 << 20)
    ap.add_argument("--timeout", type=float, default=7200)
    a = ap.parse_args(argv)
    root = OUT / "targets" / a.target / a.tag
    root.mkdir(parents=True, exist_ok=True)
    try:
        idx = [int(x) for x in a.select.split(",")] if a.select else list(range(a.chunks))
    except ValueError:
        idx = [-1]
    if not all(0 <= i < a.chunks for i in idx):
        ap.error(f"--select needs chunk indices below --chunks {a.chunks}: {a.select}")
    log = root / "driver.log"
    rows = []
    if not a.no_record:
        with ThreadPoolExecutor(a.parallel) as ex:
            for r in ex.map(lambda i: record_chunk(MODULES[a.target], a.python, root, i, a.chunks,
                                                    a.only, a.snapshot_max, a.timeout,
                                                    a.functional_only), idx):
                rows.append(r)
                log_row(log, "record", r, 600)
    if not a.no_analyze and not a.functional_only:
        for i in idx:
            try:
                r = analyze_chunk(root, i, a.all_kernels, a.workers, a.repeats, a.sem_time_limit)
            except Exception as e:  # noqa: BLE001 - reported; the other chunks go on
                r = {"chunk": i, "error": f"analysis: {type(e).__name__}: {e}"[:2000]}
            rows.append(r)
            log_row(log, "analyze", r, 1500)
    s = summarize(root, a.chunks)
    if a.triage and s["functional_non_ok"]:
        from .triage import triage_rows
        triaged = triage_rows(MODULES[a.target], a.python, s["functional_non_ok"],
                              timeout=min(a.timeout, 180.0))
        s["functional_non_ok"] = triaged
        s["bugs"] += [r for r in triaged if r.get("tier") == "confirmed"]
        (root / "summary.json").write_text(json.dumps(s, indent=1, default=str))
    print(json.dumps({"functional": s["functional"], "findings": s["findings"],
                      "bugs": len(s["bugs"])}))
    return exit_status(rows, len(s["bugs"]))


if __name__ == "__main__":
    sys.exit(main())
