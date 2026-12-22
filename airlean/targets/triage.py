"""Triage gate for target harness functional candidates (`airlean/targets/inductor.py`,
`airlean/targets/mlx_jit.py`).

Each functional candidate (status `mismatch` or `error`) is re-run through the fuzz triage
criteria and decided by Lean (`verdictcheck` `observed`):
  * `error` candidates -> `observed` path `"gpu-error"` (`AIRLean.Verdict.Observed.gpuError`):
    3/3 GPU runs raise the same library-internal error class, the CPU run succeeds without
    raising, and a fresh GPU subprocess reproduces the same error class -> CONFIRMED, else SUSPECT.
  * `mismatch` candidates -> `observed` path `"harness"` (`AIRLean.Verdict.Observed.harness`):
    exact comparison (no float rounding ambiguity), finite inputs, 3/3 GPU runs produce the
    same mismatch detail, the CPU run is `ok`, and a fresh GPU subprocess reproduces the same
    mismatch -> CONFIRMED, else SUSPECT.
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
from pathlib import Path

from airlean.lean import observed

from ..dispatch import CONFIRMED, SUSPECT
from ..fuzz.triage import _etype, classify_gpu_error
from ..paths import REPO


def _run_harness(module: str, python: str, case_id: str, *, device: str = "gpu",
                 repeat: int = 1, timeout: float = 120.0) -> tuple[int, list[dict]]:
    """Run one exact harness case in a subprocess and parse its JSONL output rows."""
    env = dict(os.environ)
    pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{REPO}{os.pathsep}{pp}" if pp else str(REPO)
    with tempfile.TemporaryDirectory(prefix="airlean-target-triage-") as tmp:
        out = Path(tmp) / "out.jsonl"
        argv = [python, "-m", module, "--exact-case", case_id, "--device", device,
                "--repeat", str(repeat), "--out", str(out)]
        try:
            r = subprocess.run(argv, env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return -999, []
        rows = []
        if out.exists():
            for line in out.read_text().splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    rows.append(json.loads(line))
                except ValueError:
                    pass
        return r.returncode, rows


def _detail_key(row: dict) -> str:
    return json.dumps(row.get("detail"), sort_keys=True, default=str)


def _same_error(e1: str | None, e2: str | None) -> bool:
    if not e1 or not e2:
        return False
    return _etype(e1) == _etype(e2) and classify_gpu_error(e1) == classify_gpu_error(e2)


def triage_case(module: str, python: str, row: dict, *, timeout: float = 120.0,
                runner=_run_harness) -> dict:
    """Run 3/3 GPU, CPU, and fresh-process checks on candidate `row` and ask `verdictcheck`
    to decide CONFIRMED vs SUSPECT. Returns a copy of `row` with `tier` and `triage` set."""
    cid = str(row.get("case") or "")
    status = row.get("status")
    out = dict(row)
    if status == "error":
        orig_err = str(row.get("error") or "")
        rc3, reps3 = runner(module, python, cid, device="gpu", repeat=3, timeout=timeout)
        if rc3 != 0:
            errors = [None, None, None]
        else:
            errors = [
                (r.get("error") if r.get("status") == "error" else None)
                for r in reps3[:3]
            ]
            while len(errors) < 3:
                errors.append(None)
        rc_cpu, cpu_rows = runner(module, python, cid, device="cpu", repeat=1, timeout=timeout)
        if rc_cpu == 0 and cpu_rows and cpu_rows[0].get("status") != "error":
            cpu_error = None
        elif cpu_rows and cpu_rows[0].get("error"):
            cpu_error = str(cpu_rows[0]["error"])
        else:
            cpu_error = f"cpu subprocess exited {rc_cpu}"
        rc_f, fresh_rows = runner(module, python, cid, device="gpu", repeat=1, timeout=timeout)
        fresh_err = (fresh_rows[0].get("error")
                     if rc_f == 0 and fresh_rows and fresh_rows[0].get("status") == "error"
                     else None)
        fresh = ("REPRODUCED"
                 if _same_error(errors[0], orig_err) and _same_error(errors[0], fresh_err)
                 else "NOT_REPRODUCED")
        obs = {"errors": errors, "kb_internal": "", "cpu_error": cpu_error, "fresh": fresh}
        from airlean.engine import findings as FD
        from airlean.lean import seal
        with seal.ensure_session() as (seal_log, _owned):
            ok, text = observed.decide("gpu-error", obs)
            out["tier"] = CONFIRMED if ok else SUSPECT
            out["triage"] = {"path": "gpu-error", "lean": text, "obs": obs}
            FD.cap_untested_dict(out, source="gpu-error")
            seal.verify_dict_records([out], seal_log, source="gpu-error",
                                     kind_fn=lambda _r: "gpu-error")
        return out

    if status == "mismatch":
        want = _detail_key(row)
        rc3, reps3 = runner(module, python, cid, device="gpu", repeat=3, timeout=timeout)
        reps = (sum(1 for r in reps3[:3] if r.get("status") == "mismatch" and _detail_key(r) == want)
                if rc3 == 0 else 0)
        rc_cpu, cpu_rows = runner(module, python, cid, device="cpu", repeat=1, timeout=timeout)
        cpu_ok = bool(rc_cpu == 0 and cpu_rows and cpu_rows[0].get("status") == "ok")
        rc_f, fresh_rows = runner(module, python, cid, device="gpu", repeat=1, timeout=timeout)
        fresh = ("REPRODUCED"
                 if rc_f == 0 and fresh_rows and fresh_rows[0].get("status") == "mismatch"
                 and _detail_key(fresh_rows[0]) == want
                 else "NOT_REPRODUCED")
        obs = {
            "exact": bool(row.get("exact", False)),
            "specials": bool(row.get("specials", False)),
            "reps": reps,
            "cpu_ok": cpu_ok,
            "fresh": fresh,
        }
        from airlean.engine import findings as FD
        from airlean.lean import seal
        with seal.ensure_session() as (seal_log, _owned):
            ok, text = observed.decide("harness", obs)
            out["tier"] = CONFIRMED if ok else SUSPECT
            out["triage"] = {"path": "harness", "lean": text, "obs": obs}
            FD.cap_untested_dict(out, source="harness")
            seal.verify_dict_records([out], seal_log, source="harness",
                                     kind_fn=lambda _r: "harness")
        return out

    return out


def triage_rows(module: str, python: str, rows: list[dict], *, timeout: float = 120.0,
                runner=_run_harness) -> list[dict]:
    """Triage every candidate row (status `mismatch` or `error`) in `rows`."""
    return [
        triage_case(module, python, r, timeout=timeout, runner=runner)
        if r.get("status") in ("mismatch", "error") else r
        for r in rows
    ]
