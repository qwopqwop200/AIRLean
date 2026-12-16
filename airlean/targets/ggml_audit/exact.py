"""Exact integer-fill and strided-vs-contiguous layout value checks for ggml Metal (#63 / C12).

Uses bounded signed-integer fills (`qK`, values in `[-K, K]`) chosen so every partial sum stays
below `2^p` (order-independent exactness in `f32`, `f16`, and `bf16`), and compares:

1. Metal vs CPU (`mtl_vs_cpu.exact_diff == 0`), and
2. Metal on strided/permuted views vs Metal on `ggml_cont()` copies (`mtl_vs_mtlref.exact_diff == 0`).

Any non-zero `exact_diff` on an exact op with exact CPU consistency (`cpu_vs_cpuref.exact_diff == 0`)
is re-run 3/3 and in a fresh process, and confirmed strictly by Lean (`verdictcheck` `observed`
`"ggml-exact"`, `AIRLean.Verdict.Observed.ggmlExact`).
"""
from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Optional

from ... import observed
from .runner import build_harness

#: ggml ops that are order-independent exact on small signed integer fills (`< 2^p`).
EXACT_OPS = frozenset({
    "ADD", "SUB", "MUL", "MUL_MAT", "SUM", "SUM_ROWS", "CUMSUM",
    "CPY", "DUP", "CONT", "REPEAT", "GET_ROWS", "DIAG", "TRI", "MEAN",
})


def exact_cases(ops: Optional[list[str]] = None) -> list[tuple[str, str]]:
    """Return `(op, harness_spec)` pairs with order-independent bounded integer fills (`q1`/`q2`)
    across contiguous and non-contiguous (`p` permute, `t` transpose, `pad`, `off`) layouts."""
    all_specs: list[tuple[str, str]] = []
    for dt, qk in (("f32", "q4"), ("f16", "q2"), ("bf16", "q1")):
        # Elementwise ADD / SUB / MUL (contiguous & strided layouts)
        for op in ("ADD", "SUB", "MUL"):
            for lay in ("c", "pad", "p", "off"):
                all_specs.append((op, f"{op}|{dt}:16x8x2x1:{lay}:{qk}|{dt}:16x8x2x1:c:{qk}"))
        # MUL_MAT: inner dim K=16, |a|*|b| <= 16*K^2: q4->256 < 2^24, q2->64 < 2^11, q1->16 < 2^8
        for lay in ("c", "pad", "off"):
            all_specs.append(("MUL_MAT", f"MUL_MAT|{dt}:16x8x1x1:{lay}:{qk}|{dt}:16x6x1x1:c:{qk}"))
        # Reductions & scans (sum < 2^p)
        for op in ("SUM", "SUM_ROWS", "CUMSUM"):
            for lay in ("c", "pad", "off"):
                all_specs.append((op, f"{op}|{dt}:16x4x1x1:{lay}:{qk}"))
        # Power-of-two MEAN (ne0 = 16 = 2^4, sum <= 16*qk < 2^p)
        for lay in ("c", "pad"):
            all_specs.append(("MEAN", f"MEAN|{dt}:16x4x1x1:{lay}:{qk}"))
        # Data-movement & layout ops
        for op in ("DUP", "CONT"):
            for lay in ("c", "pad", "p", "off"):
                all_specs.append((op, f"{op}|{dt}:16x8x2x1:{lay}:{qk}"))
        all_specs.append(("CPY", f"CPY|{dt}:16x8x2x1:p:{qk}|{dt}:16x8x2x1:c:z"))
        all_specs.append(("REPEAT", f"REPEAT|{dt}:8x4x1x1:pad:{qk}|{dt}:16x8x1x1:c:z"))
        all_specs.append(("GET_ROWS", f"GET_ROWS|{dt}:16x8x1x1:pad:{qk}|i32:4x1x1x1:c:i8"))
    if ops is not None:
        want = {o.upper() for o in ops}
        return [(op, sp) for op, sp in all_specs if op in want]
    return all_specs


def is_exact_spec(spec: str) -> tuple[bool, bool]:
    """Return `(exact_op, exact_fill)` for a harness spec string."""
    parts = spec.split("|")
    op = parts[0].split(":", 1)[0].upper()
    exact_op = op in EXACT_OPS
    srcs = [p for p in parts[1:] if p and p != "-"]
    if not srcs:
        return exact_op, False
    exact_fill = True
    for s in srcs:
        fs = s.split(":")
        dt = fs[0].lower()
        fill = fs[3] if len(fs) > 3 and fs[3] else "r"
        if dt.startswith("i"):
            continue
        if fill in ("z",) or (fill.startswith(("q", "g", "i")) and fill[1:].isdigit()):
            continue
        exact_fill = False
        break
    return exact_op, exact_fill


def judge_exact(exact_op: bool, exact_fill: bool, cpu_consistent: bool,
                exact_diff: int, reps: int, fresh: str) -> tuple[str, str]:
    """Ask Lean (`verdictcheck` `observed` `ggml-exact`) whether a ggml exact-design or
    strided-vs-contiguous mismatch is CONFIRMED or SUSPECT."""
    ok, note = observed.decide("ggml-exact", {
        "exact_op": bool(exact_op),
        "exact_fill": bool(exact_fill),
        "cpu_consistent": bool(cpu_consistent),
        "exact_diff": int(exact_diff),
        "reps": int(reps),
        "fresh": fresh,
    })
    return ("confirmed" if ok else "suspect"), note


def _run_one(harness: Path, spec: str, timeout: float = 60.0) -> Optional[dict]:
    r = subprocess.run([str(harness), "one", spec], capture_output=True, text=True, timeout=timeout)
    for ln in r.stdout.splitlines():
        if ln.startswith("RESULT "):
            return json.loads(ln[7:])
    return None


def _exact_diff_of(res: dict) -> tuple[bool, int, str]:
    """Return `(cpu_consistent, exact_diff, relation)` from a harness RESULT JSON dict."""
    cc = res.get("cpu_vs_cpuref")
    cpu_ok = True if cc is None else (int(cc.get("exact_diff", 0)) == 0 and int(res.get("guard_cpu", 0)) == 0)
    mc = res.get("mtl_vs_cpu") or {}
    mm = res.get("mtl_vs_mtlref") or {}
    d_mc = int(mc.get("exact_diff", 0))
    d_mm = int(mm.get("exact_diff", 0))
    if d_mm > 0:
        return cpu_ok, d_mm, "strided-vs-contiguous"
    if d_mc > 0:
        return cpu_ok, d_mc, "metal-vs-cpu"
    return cpu_ok, 0, "ok"


def run_exact_suite(src: Path, build: Path, *, ops: Optional[list[str]] = None,
                    workdir: Optional[Path] = None) -> dict:
    """Build the harness and run the exact integer-fill & strided-vs-contiguous suite on Metal."""
    tmp_ctx = tempfile.TemporaryDirectory(prefix="airlean-ggml-exact-") if workdir is None else None
    wd = Path(tmp_ctx.name) if tmp_ctx is not None else Path(workdir)
    wd.mkdir(parents=True, exist_ok=True)
    try:
        harness, _ = build_harness(Path(src), Path(build), wd / "ggml_audit_harness")
        cases = exact_cases(ops)
        ran = supported = 0
        findings: list[dict] = []
        for op, spec in cases:
            res = _run_one(harness, spec)
            if res is None or res.get("status") != "ran":
                continue
            supported += 1
            ran += 1
            cpu_ok, ediff, rel = _exact_diff_of(res)
            if ediff == 0:
                continue
            # Reproduce 3/3 in fresh harness invocations
            reps = 1
            for _ in range(2):
                r2 = _run_one(harness, spec)
                if r2 and r2.get("status") == "ran" and _exact_diff_of(r2)[1] > 0:
                    reps += 1
            r_fresh = _run_one(harness, spec)
            fresh = "REPRODUCED" if (r_fresh and r_fresh.get("status") == "ran" and _exact_diff_of(r_fresh)[1] > 0) else "CLEAN"
            ex_op, ex_fill = is_exact_spec(spec)
            tier, note = judge_exact(ex_op, ex_fill, cpu_ok, ediff, reps, fresh)
            findings.append({
                "op": op,
                "spec": spec,
                "relation": rel,
                "tier": tier,
                "exact_diff": ediff,
                "cpu_consistent": cpu_ok,
                "reps": reps,
                "fresh": fresh,
                "lean": note,
            })
        return {"cases": len(cases), "supported": supported, "ran": ran, "findings": findings}
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.targets.ggml_audit.exact")
    ap.add_argument("--src", required=True)
    ap.add_argument("--build", default=None)
    ap.add_argument("--ops", default=None, help="comma-separated op names")
    a = ap.parse_args(argv)
    src = Path(a.src)
    build = Path(a.build) if a.build else src / "build"
    ops = [x.strip() for x in a.ops.split(",") if x.strip()] if a.ops else None
    out = run_exact_suite(src, build, ops=ops)
    print(json.dumps(out, indent=2))
    return 1 if any(f["tier"] == "confirmed" for f in out["findings"]) else 0


if __name__ == "__main__":
    raise SystemExit(main())
