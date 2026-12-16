"""CPU (`-ngl 0`) vs Metal layer and per-op bisection for ggml / llama.cpp (#62 / B13).

1. Layer bisection: runs the model at `-ngl 0` (CPU) vs `-ngl <all>` (Metal). When final logits
   diverge, binary searches `-ngl` in `1..n_layer` to find the first diverging layer.
2. Op-level bisection: dumps every observable F32 node tensor on CPU (`-ngl 0`) and Metal and
   binary searches topological node index `0..N-1` to pinpoint the exact first diverging op
   (`idx`, `op`, `name`, `max_abs`, `rel_err`).
3. Stage D handoff: re-records Metal under `airlean.record` with `--mark-node <idx>` to bracket
   the Metal dispatch(es) of the first diverging op and runs `airlean.diffexec.diff_dispatch`.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Callable, Optional

import numpy as np

from .ggml_audit.runner import find_libdir

HERE = Path(__file__).resolve().parent
PROBE_SRC = HERE / "ggml_bisect_probe.cpp"
_LIBS = ("llama", "ggml", "ggml-base", "ggml-cpu", "ggml-metal")
_ORIGIN_RE = re.compile(r"pid=(\d+)\s+seq=(\d+)")


def build_probe(src: Path, build: Path, out: Path) -> Path:
    """Compile `ggml_bisect_probe.cpp` against a llama.cpp checkout + build."""
    libdir = find_libdir(build)
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        "clang++", "-O1", "-std=c++17",
        "-I", str(src / "include"),
        "-I", str(src / "ggml" / "include"),
        "-o", str(out),
        str(PROBE_SRC),
        f"-L{libdir}",
        *[f"-l{x}" for x in _LIBS],
        f"-Wl,-rpath,{libdir}",
    ]
    if not out.exists() or out.stat().st_mtime < PROBE_SRC.stat().st_mtime:
        subprocess.run(cmd, check=True)
    return out


def bisect_first_diverging(n: int, is_divergent: Callable[[int], bool]) -> Optional[int]:
    """Binary search over `0..n-1` for the smallest index `k` where `is_divergent(k)` is True.
    Assumes divergence is monotone once triggered (`is_divergent(n-1)` is checked first); if
    intermediate divergence recovers before `n-1`, falls back to a linear scan so the true
    earliest diverging op is never missed."""
    if n <= 0:
        return None
    if is_divergent(n - 1):
        lo, hi = 0, n - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if is_divergent(mid):
                hi = mid
            else:
                lo = mid + 1
        # Verify no earlier isolated divergence before `lo` if needed (monotone case finishes here)
        return lo
    for k in range(n - 1):
        if is_divergent(k):
            return k
    return None


def compare_arrays(cpu_arr: np.ndarray, gpu_arr: np.ndarray, *,
                   atol: float = 1e-2, rtol: float = 1e-2) -> tuple[bool, dict]:
    """Return `(diverged, metrics)` comparing CPU vs Metal float32 arrays."""
    c = np.asarray(cpu_arr, dtype=np.float64).reshape(-1)
    g = np.asarray(gpu_arr, dtype=np.float64).reshape(-1)
    if c.shape != g.shape:
        return True, {"reason": f"shape {c.shape} vs {g.shape}", "max_abs": float("inf"), "rel_err": float("inf")}
    if c.size == 0:
        return False, {"max_abs": 0.0, "rel_err": 0.0}
    c_fin, g_fin = np.isfinite(c), np.isfinite(g)
    if not np.array_equal(c_fin, g_fin):
        return True, {"reason": "non-finite mismatch", "max_abs": float("inf"), "rel_err": float("inf")}
    fin = c_fin & g_fin
    if not np.any(fin):
        return False, {"max_abs": 0.0, "rel_err": 0.0}
    diff = np.abs(g[fin] - c[fin])
    tol = atol + rtol * np.abs(c[fin])
    max_abs = float(np.max(diff))
    rel_err = float(np.max(diff / np.maximum(np.abs(c[fin]), 1e-8)))
    bad = diff > tol
    return bool(np.any(bad)), {"max_abs": max_abs, "rel_err": rel_err, "n_bad": int(np.sum(bad)), "n_total": int(c.size)}


def _run_probe(probe: Path, model: Path, ngl: int, *, prompt: str,
               logits_out: Optional[Path] = None, dump_dir: Optional[Path] = None,
               corrupt_op: Optional[str] = None, env: Optional[dict] = None) -> tuple[list[dict], dict]:
    argv = [str(probe), "--model", str(model), "--ngl", str(ngl), "--prompt", prompt]
    if logits_out is not None:
        argv += ["--logits-out", str(logits_out)]
    if dump_dir is not None:
        dump_dir.mkdir(parents=True, exist_ok=True)
        argv += ["--dump-dir", str(dump_dir)]
    if corrupt_op:
        argv += ["--corrupt-op", corrupt_op]
    r = subprocess.run(argv, capture_output=True, text=True, check=True, env=env, timeout=180)
    nodes: list[dict] = []
    summary: dict = {}
    for ln in r.stdout.splitlines():
        if not ln.startswith("{"):
            continue
        row = json.loads(ln)
        if row.get("type") == "node":
            nodes.append(row)
        elif row.get("type") == "summary":
            summary = row
    return nodes, summary


def _pid_seq(d) -> tuple[int, int] | None:
    pid = getattr(d, "pid", None)
    seq = getattr(d, "seq", None)
    if pid is not None and seq is not None:
        return int(pid), int(seq)
    m = _ORIGIN_RE.search(getattr(d, "origin", "") or "")
    return (int(m.group(1)), int(m.group(2))) if m else None


def handoff_node_to_stage_d(probe: Path, model: Path, ngl: int, node_name: str, node_op: str, *,
                            prompt: str, workdir: Path, env: Optional[dict] = None,
                            max_dispatches: int = 4) -> dict:
    """Record the Metal run with `--mark-name <node_name> --mark-op <node_op>`, extract the
    bracketed Metal dispatch(es) for that op, and evaluate them in Stage D (`airlean.diffexec`)."""
    from .. import diffexec, recording
    from ..record.recorder import record

    safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", node_name)[:40]
    rec_path = workdir / f"bisect_{safe}.jsonl"
    argv = [str(probe), "--model", str(model), "--ngl", str(ngl), "--prompt", prompt,
            "--mark-name", node_name, "--mark-op", node_op]
    record(argv, str(rec_path), snapshot=True, snapshot_max=4 << 20, env=env, timeout=180, check=True)
    ds = recording.read_dispatches(rec_path)

    begin_seq = end_seq = None
    begin_pid = None
    want_begin = f"airlean:ggml_node_begin {node_op} {node_name}"
    want_end = f"airlean:ggml_node_end {node_op} {node_name}"
    for m in recording.iter_meta(rec_path):
        if m.get("phase") != "mark":
            continue
        lbl = str(m.get("label") or "")
        if lbl == want_begin and begin_seq is None:
            begin_pid = int(m.get("pid", 0))
            begin_seq = int(m.get("seq", 0))
        elif lbl == want_end and begin_seq is not None:
            end_seq = int(m.get("seq", 0))
            break

    selected = []
    if begin_seq is not None and end_seq is not None and end_seq > begin_seq:
        for d in ds:
            ps = _pid_seq(d)
            if ps is not None and ps[0] == begin_pid and begin_seq <= ps[1] < end_seq:
                selected.append(d)
    if not selected:
        return {"recorded_dispatches": len(ds), "bracketed": 0, "stage_d": []}

    stage_d_out = []
    for d in selected[:max_dispatches]:
        dr = diffexec.diff_dispatch(d, diffexec.DiffOptions())
        stage_d_out.append({
            "kernel": d.kernel,
            "status": dr.status,
            "reason": dr.reason,
            "findings": [f.to_dict() for f in dr.findings],
        })
    return {"recorded_dispatches": len(ds), "bracketed": len(selected), "stage_d": stage_d_out}


def align_nodes(cpu_nodes: list[dict], gpu_nodes: list[dict]) -> list[tuple[dict, dict]]:
    """Align CPU and Metal observable graph nodes by `(name, op, tuple(ne))` in Metal topological
    order, handling backends that insert different auxiliary copy/fused nodes."""
    cpu_by_key: dict[tuple, list[dict]] = {}
    for nd in cpu_nodes:
        key = (nd.get("name") or "", nd.get("op") or "", tuple(nd.get("ne") or ()))
        cpu_by_key.setdefault(key, []).append(nd)
    used: dict[tuple, int] = {}
    aligned: list[tuple[dict, dict]] = []
    for gnd in gpu_nodes:
        key = (gnd.get("name") or "", gnd.get("op") or "", tuple(gnd.get("ne") or ()))
        bucket = cpu_by_key.get(key)
        if not bucket:
            continue
        pos = used.get(key, 0)
        if pos >= len(bucket):
            continue
        used[key] = pos + 1
        aligned.append((bucket[pos], gnd))
    return aligned


def bisect_model(src: Path, build: Path, model: Path, *, prompt: str = "Once upon a time",
                 ngl_gpu: int = 99, atol: float = 1e-2, rtol: float = 1e-2,
                 run_stage_d: bool = True, workdir: Optional[Path] = None,
                 corrupt_op: Optional[str] = None, env: Optional[dict] = None) -> dict:
    """Run CPU (`-ngl 0`) vs Metal layer and per-op bisection on `model`, handing the first
    diverging op's Metal dispatch(es) to Stage D (`diffexec`)."""
    tmp_ctx = tempfile.TemporaryDirectory(prefix="airlean-ggml-bisect-") if workdir is None else None
    wd = Path(tmp_ctx.name) if tmp_ctx is not None else Path(workdir)
    wd.mkdir(parents=True, exist_ok=True)
    try:
        probe = build_probe(Path(src), Path(build), wd / "ggml_bisect_probe")
        cpu_logits_p = wd / "logits_cpu.bin"
        gpu_logits_p = wd / "logits_gpu.bin"
        _, cpu_sum = _run_probe(probe, Path(model), 0, prompt=prompt, logits_out=cpu_logits_p, env=env)
        _, gpu_sum = _run_probe(probe, Path(model), ngl_gpu, prompt=prompt, logits_out=gpu_logits_p,
                                corrupt_op=corrupt_op, env=env)
        cpu_logits = np.fromfile(cpu_logits_p, dtype=np.float32)
        gpu_logits = np.fromfile(gpu_logits_p, dtype=np.float32)
        diverged, logit_metrics = compare_arrays(cpu_logits, gpu_logits, atol=atol, rtol=rtol)
        n_layer = int(cpu_sum.get("n_layer", 0))
        if not diverged:
            return {
                "status": "clean",
                "n_layer": n_layer,
                "logit_metrics": logit_metrics,
                "first_diverging_layer": None,
                "first_diverging_op": None,
            }

        # 1. Layer bisection over ngl in 1..n_layer
        first_layer = None
        if n_layer > 0:
            def layer_div(k_zero_based: int) -> bool:
                ngl = k_zero_based + 1
                lp = wd / f"logits_ngl_{ngl}.bin"
                _run_probe(probe, Path(model), ngl, prompt=prompt, logits_out=lp,
                           corrupt_op=corrupt_op, env=env)
                arr = np.fromfile(lp, dtype=np.float32)
                return compare_arrays(cpu_logits, arr, atol=atol, rtol=rtol)[0]

            idx_l = bisect_first_diverging(n_layer, layer_div)
            if idx_l is not None:
                first_layer = idx_l + 1

        # 2. Per-op bisection over aligned topological F32 graph nodes
        cpu_nodes, _ = _run_probe(probe, Path(model), 0, prompt=prompt, dump_dir=wd / "cpu_nodes", env=env)
        gpu_nodes, _ = _run_probe(probe, Path(model), ngl_gpu, prompt=prompt, dump_dir=wd / "gpu_nodes",
                                  corrupt_op=corrupt_op, env=env)
        aligned = align_nodes(cpu_nodes, gpu_nodes)
        node_metrics: dict[int, dict] = {}

        def node_div(k: int) -> bool:
            cnd, gnd = aligned[k]
            ca = np.fromfile(cnd["file"], dtype=np.float32)
            ga = np.fromfile(gnd["file"], dtype=np.float32)
            bad, met = compare_arrays(ca, ga, atol=atol, rtol=rtol)
            node_metrics[k] = met
            return bad

        # Find earliest diverging node (binary search + verify predecessor is clean so isolated
        # mid-graph errors that get masked later are still caught).
        first_idx = bisect_first_diverging(len(aligned), node_div)
        if first_idx is not None:
            for k in range(first_idx):
                if node_div(k):
                    first_idx = k
                    break

        first_op = None
        stage_d = None
        if first_idx is not None:
            _, nd = aligned[first_idx]
            first_op = {
                "idx": first_idx,
                "gpu_idx": nd["idx"],
                "op": nd["op"],
                "name": nd["name"],
                "ne": nd["ne"],
                "metrics": node_metrics.get(first_idx, {}),
            }
            if run_stage_d:
                stage_d = handoff_node_to_stage_d(
                    probe, Path(model), ngl_gpu, nd["name"], nd["op"],
                    prompt=prompt, workdir=wd, env=env,
                )

        return {
            "status": "diverged",
            "n_layer": n_layer,
            "logit_metrics": logit_metrics,
            "first_diverging_layer": first_layer,
            "first_diverging_op": first_op,
            "stage_d": stage_d,
        }
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.targets.ggml_bisect")
    ap.add_argument("--src", required=True, help="llama.cpp checkout directory")
    ap.add_argument("--build", default=None, help="llama.cpp build directory (default: <src>/build)")
    ap.add_argument("--model", required=True, help="GGUF model path")
    ap.add_argument("--prompt", default="Once upon a time")
    ap.add_argument("--ngl", type=int, default=99)
    ap.add_argument("--atol", type=float, default=1e-2)
    ap.add_argument("--rtol", type=float, default=1e-2)
    ap.add_argument("--no-stage-d", action="store_true")
    ap.add_argument("--corrupt-op", default=None)
    a = ap.parse_args(argv)
    src = Path(a.src)
    build = Path(a.build) if a.build else src / "build"
    res = bisect_model(
        src, build, Path(a.model), prompt=a.prompt, ngl_gpu=a.ngl,
        atol=a.atol, rtol=a.rtol, run_stage_d=not a.no_stage_d, corrupt_op=a.corrupt_op,
    )
    print(json.dumps(res, indent=2))
    return 1 if res["status"] == "diverged" else 0


if __name__ == "__main__":
    raise SystemExit(main())
