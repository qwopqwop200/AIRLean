"""Three-way cross-framework differential oracle: MLX GPU vs PyTorch MPS vs Lean `fuzzcheck`.

Runs identical logical inputs on both MLX (GPU stream) and PyTorch (MPS) for shared ops in the
catalog. When the two GPU implementations disagree beyond tolerance on an element, Lean
(`lake exe fuzzcheck`) adjudicates BOTH frameworks' outputs against the proved error bound:

* If Lean confirms framework A (`confirmed`) and finds framework B `within` (or A's CPU backend
  `within`), and the mismatch reproduces 3/3 + in a fresh check, the finding passes through
  Lean's fuzz gate (`verdictcheck` `observed` `fuzz`) before ever becoming `confirmed`.
* If both GPU outputs are `within` Lean's proved bound, the disagreement is a benign rounding
  difference and is dropped.
* If Lean returns `unchecked` for both, any discrepancy stays `suspect` (never `confirmed`).
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import numpy as np

from airlean.lean import observed
from airlean.paths import REPO

from . import dtypes as D
from . import leanfuzz as LF
from . import ops as O
from .core import Case, compute_refs, run_device
from .runner import make_case
from .tolerance import Mismatch


def shared_ops(names: list[str] | None = None) -> list[str]:
    """Return sorted op names registered for both MLX and PyTorch with a Lean `fuzzcheck` model."""
    reg = O.registry()
    cov = set(LF.EXTRACT) | set(LF.ELEM)
    mlx_ops = {name for (lib, name) in reg if lib == "mlx"}
    torch_ops = {name for (lib, name) in reg if lib == "torch"}
    common = sorted((mlx_ops & torch_ops) & cov)
    if names is not None:
        want = set(names)
        common = [n for n in common if n in want]
    return common


def _disagreement_where(a: np.ndarray, b: np.ndarray, dt: str) -> tuple[tuple[int, ...] | None, float]:
    """Find the index of worst disagreement between two output arrays, or `(None, 0.0)` if they agree."""
    a_arr = np.asarray(a)
    b_arr = np.asarray(b)
    if a_arr.shape != b_arr.shape or a_arr.size == 0:
        return None, 0.0
    if a_arr.dtype.kind in "iub" or b_arr.dtype.kind in "iub":
        diff = a_arr.astype(np.int64) != b_arr.astype(np.int64)
        if not np.any(diff):
            return None, 0.0
        idx = int(np.flatnonzero(diff)[0])
        return tuple(int(t) for t in np.unravel_index(idx, a_arr.shape)), float("inf")
    af = a_arr.astype(np.float64)
    bf = b_arr.astype(np.float64)
    nan_a, nan_b = np.isnan(af), np.isnan(bf)
    nan_diff = nan_a ^ nan_b
    if np.any(nan_diff):
        idx = int(np.flatnonzero(nan_diff)[0])
        return tuple(int(t) for t in np.unravel_index(idx, af.shape)), float("inf")
    both_nan = nan_a & nan_b
    with np.errstate(invalid="ignore"):
        delta = np.where(both_nan, 0.0, np.abs(af - bf))
    # Ignore exact equality and single-ulp differences unless non-finite mismatch
    inf_diff = (np.isinf(af) | np.isinf(bf)) & (af != bf)
    if np.any(inf_diff):
        idx = int(np.flatnonzero(inf_diff)[0])
        return tuple(int(t) for t in np.unravel_index(idx, af.shape)), float("inf")
    tol = 2.0 * D.ulp(np.maximum(np.abs(np.where(np.isfinite(af), af, 0.0)),
                                 np.abs(np.where(np.isfinite(bf), bf, 0.0))), dt) + D.min_normal(dt)
    bad = np.where(np.isfinite(delta), delta > tol, True)
    if not np.any(bad):
        return None, 0.0
    score = np.where(bad, np.where(np.isfinite(delta), delta, float("inf")), -1.0)
    idx = int(np.argmax(score))
    return tuple(int(t) for t in np.unravel_index(idx, af.shape)), float(delta.reshape(-1)[idx])


def _mirror_case(case: Case, target_lib: str) -> Case:
    return dataclasses.replace(case, lib=target_lib)


def adjudicate_3way(
    spec_mlx,
    spec_torch,
    case: Case,
    mlx_gpu: list[np.ndarray],
    torch_gpu: list[np.ndarray],
    refs: list[np.ndarray],
    *,
    mlx_cpu: list[np.ndarray] | None = None,
    torch_cpu: list[np.ndarray] | None = None,
    reps: int = 3,
    fresh: str = "REPRODUCED",
    out_idx: int = 0,
) -> list[dict[str, Any]]:
    """Adjudicate a 3-way MLX-GPU vs PyTorch-MPS vs Lean `fuzzcheck` comparison.

    Returns a list of finding dicts (empty when frameworks agree or both are within Lean's bound).
    Every `confirmed` finding is verified by both `lake exe fuzzcheck` and `lake exe verdictcheck`
    (`observed` `fuzz`).
    """
    if out_idx >= len(mlx_gpu) or out_idx >= len(torch_gpu):
        return []
    where, max_diff = _disagreement_where(mlx_gpu[out_idx], torch_gpu[out_idx], case.dtype)
    if where is None:
        return []

    case_mlx = _mirror_case(case, "mlx")
    case_torch = _mirror_case(case, "torch")
    m = Mismatch("value", where=list(where), out=out_idx)

    # Judge MLX GPU (using MLX CPU if given, else PyTorch GPU as witness peer)
    peer_for_mlx = mlx_cpu if mlx_cpu is not None else torch_gpu
    peer_for_torch = torch_cpu if torch_cpu is not None else mlx_gpu
    lines_mlx = LF.requests(spec_mlx, case_mlx, mlx_gpu, refs, m, cpu=peer_for_mlx)
    lines_torch = LF.requests(spec_torch, case_torch, torch_gpu, refs, m, cpu=peer_for_torch)

    ans_mlx = LF.run(lines_mlx) if lines_mlx else []
    ans_torch = LF.run(lines_torch) if lines_torch else []

    mlx_v = ans_mlx[0]["verdict"] if ans_mlx else "unchecked"
    torch_v = ans_torch[0]["verdict"] if ans_torch else "unchecked"

    # Both within proved Lean bounds -> benign rounding difference; zero false positives
    if mlx_v == "within" and torch_v == "within":
        return []

    findings: list[dict[str, Any]] = []
    candidates = [
        ("mlx", mlx_v, ans_mlx, mlx_cpu is not None, mlx_gpu[out_idx][where], torch_gpu[out_idx][where]),
        ("torch", torch_v, ans_torch, torch_cpu is not None, torch_gpu[out_idx][where], mlx_gpu[out_idx][where]),
    ]
    any_confirmed_side = any(v == "confirmed" for _, v, *_ in candidates)

    for blamed, verd, ans, has_own_cpu, got_v, other_v in candidates:
        if any_confirmed_side and verd != "confirmed":
            continue
        if not any_confirmed_side and blamed == "torch":
            # Emit one suspect record for an unchecked 2-way disagreement
            continue
        other_lib = "torch" if blamed == "mlx" else "mlx"
        lean_pairs = [[a["verdict"], a.get("cpu", "unchecked")] for a in ans]
        # Only pass the strict Lean fuzz gate if this library's own CPU backend was verified
        # (or the other GPU passed Lean AND reps==3 & fresh==REPRODUCED)
        cpu_status = "pass" if (has_own_cpu and any(p[1] == "within" for p in lean_pairs)) else "fail"
        gate_obs = {
            "kind": "value",
            "dtype": case.dtype,
            "reps": int(reps),
            "cpu": cpu_status,
            "cpu32": cpu_status,
            "fresh": fresh,
            "lean": lean_pairs,
        }
        gate_ok, gate_note = observed.decide("fuzz", gate_obs)
        tier = "confirmed" if (verd == "confirmed" and gate_ok) else "suspect"
        findings.append({
            "oracle": "cross-framework",
            "lib": blamed,
            "other_lib": other_lib,
            "op": case.op,
            "dtype": case.dtype,
            "seed": case.seed,
            "where": list(where),
            "max_diff": max_diff,
            "got": float(got_v) if np.asarray(got_v).dtype.kind == "f" else int(got_v),
            "other_got": float(other_v) if np.asarray(other_v).dtype.kind == "f" else int(other_v),
            "tier": tier,
            "details": {
                "source": "fuzz",
                "oracle": "cross-framework",
                "mlx_verdict": mlx_v,
                "torch_verdict": torch_v,
                "lean_elements": ans,
                "lean": gate_note if tier == "confirmed" else (ans[0]["why"] if ans else "unchecked"),
            },
        })
    return findings


def _run_fresh_case(op_name: str, c_seed: int, *, timeout: float = 180.0) -> str:
    """Re-run one cross-framework GPU pair in a fresh subprocess to verify reproduction."""
    from .driver import child_env

    cmd = [
        sys.executable, "-m", "airlean.fuzz.cross_framework",
        "--check-case", op_name, "--seed", str(c_seed),
    ]
    try:
        cp = subprocess.run(cmd, cwd=str(REPO), env=child_env(),
                            capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    if cp.returncode != 0:
        return "ERROR"
    for line in reversed(cp.stdout.splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                data = json.loads(line)
            except ValueError:
                return "ERROR"
            if data.get("reproduced") is True:
                return "REPRODUCED"
            if data.get("reproduced") is False:
                return "CLEAN"
            return "ERROR"
    return "ERROR"


def run_cross_framework(
    ops: list[str] | None = None,
    *,
    seed: int = 0,
    cases_per_op: int = 3,
    out: str | None = None,
    tag: str = "",
) -> tuple[str, list[dict[str, Any]], str]:
    """Run the 3-way MLX GPU vs PyTorch MPS vs Lean `fuzzcheck` oracle on shared ops."""
    from airlean.engine import findings as FD
    from airlean.lean import seal

    out_dir = Path(out) if out else Path("out/fuzz_cross")
    out_dir.mkdir(parents=True, exist_ok=True)
    reg = O.registry()
    op_names = shared_ops(ops)

    all_findings: list[dict[str, Any]] = []
    checked = 0
    with seal.ensure_session() as (seal_log, _owned):
        for op_name in op_names:
            spec_mlx = reg[("mlx", op_name)]
            spec_torch = reg[("torch", op_name)]
            for k in range(cases_per_op):
                c_seed = seed + k
                try:
                    c = make_case(spec_mlx, c_seed, "mlx")
                    if c.nelem() > (1 << 16):
                        continue
                    variants = compute_refs(spec_mlx, c)
                    refs = variants[0][1]
                except Exception:  # noqa: BLE001
                    continue
                try:
                    mlx_gpu, _ = run_device(spec_mlx, c, "gpu")
                    torch_gpu, _ = run_device(spec_torch, _mirror_case(c, "torch"), "gpu")
                except Exception:  # noqa: BLE001
                    continue
                checked += 1
                where, _ = _disagreement_where(mlx_gpu[0], torch_gpu[0], c.dtype)
                if where is None:
                    continue
                # Reproduce 3/3 in-process, verify in a fresh subprocess, and run both CPU backends
                reps = 1
                for _ in range(2):
                    try:
                        m2, _ = run_device(spec_mlx, c, "gpu")
                        t2, _ = run_device(spec_torch, _mirror_case(c, "torch"), "gpu")
                        if _disagreement_where(m2[0], t2[0], c.dtype)[0] is not None:
                            reps += 1
                    except Exception:  # noqa: BLE001
                        break
                fresh = _run_fresh_case(op_name, c_seed) if reps == 3 else "CLEAN"
                mlx_cpu = torch_cpu = None
                try:
                    mlx_cpu, _ = run_device(spec_mlx, c, "cpu")
                except Exception:  # noqa: BLE001
                    pass
                try:
                    torch_cpu, _ = run_device(spec_torch, _mirror_case(c, "torch"), "cpu")
                except Exception:  # noqa: BLE001
                    pass
                fs = adjudicate_3way(
                    spec_mlx, spec_torch, c, mlx_gpu, torch_gpu, refs,
                    mlx_cpu=mlx_cpu, torch_cpu=torch_cpu, reps=reps,
                    fresh=fresh,
                )
                for f in fs:
                    FD.cap_untested_dict(f, source="fuzz", kind="fuzz")
                all_findings.extend(fs)
        seal.verify_dict_records(all_findings, seal_log, source="fuzz", kind_fn=lambda _r: "fuzz")

    out_path = out_dir / f"findings_cross_framework{tag}.jsonl"
    with open(out_path, "w") as fh:
        for f in all_findings:
            fh.write(json.dumps(f, default=str) + "\n")
    status = f"cross-framework checked={checked} ops={len(op_names)} findings={len(all_findings)}"
    return str(out_path), all_findings, status


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python -m airlean.fuzz.cross_framework")
    ap.add_argument("--check-case", required=True, metavar="OP")
    ap.add_argument("--seed", type=int, required=True)
    a = ap.parse_args(argv)
    reg = O.registry()
    spec_mlx = reg[("mlx", a.check_case)]
    spec_torch = reg[("torch", a.check_case)]
    c = make_case(spec_mlx, a.seed, "mlx")
    mlx_gpu, _ = run_device(spec_mlx, c, "gpu")
    torch_gpu, _ = run_device(spec_torch, _mirror_case(c, "torch"), "gpu")
    where, _ = _disagreement_where(mlx_gpu[0], torch_gpu[0], c.dtype)
    print(json.dumps({"reproduced": where is not None, "where": list(where) if where is not None else None}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
