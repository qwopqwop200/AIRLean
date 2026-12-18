"""Call-order / cache-state oracle (C1).

Detects bugs where a library's kernel or graph cache reuses stale state across calls:
running `op(pA)` followed by `op(pB)` in one process gives a different output for `pB` than
running `op(pB)` alone in a fresh process.

Confirmation is decided by Lean (`verdictcheck` `observed` `"call-order"`,
`AIRLean.Verdict.Observed.callOrder`):
  * non-atomic op on finite inputs;
  * `op(pA); op(pB)` differs bit-for-bit from solo `op(pB)`;
  * 3/3 fresh two-call runs give the identical polluted output for `pB`;
  * 2/2 fresh solo runs of `op(pB)` agree with each other bit-for-bit;
  * CPU sequence `[op(pA); op(pB)]` agrees bit-for-bit with CPU solo `[op(pB)]`;
  * the generated standalone two-call repro script reproduces the difference in a fresh process.
"""
from __future__ import annotations

import base64
import json
import os
import pickle
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Optional

import numpy as np

from .. import observed
from ..dispatch import CONFIRMED, SUSPECT
from ..paths import REPO
from . import dtypes as D
from .core import Case, OpSpec, run_device


def _has_specials(case: Case) -> bool:
    for n in case.inputs:
        if case.dt(n) in D.FLOATS:
            a = np.asarray(case.logical(n), dtype=np.float64)
            if a.size and not bool(np.isfinite(a).all()):
                return True
    return False


def _outputs_equal(a: list[np.ndarray], b: list[np.ndarray]) -> bool:
    if len(a) != len(b):
        return False
    for x, y in zip(a, b):
        xa, yb = np.asarray(x), np.asarray(y)
        if xa.shape != yb.shape or xa.dtype != yb.dtype:
            return False
        if xa.size == 0:
            continue
        if xa.dtype.kind in "fc":
            av = xa.view(np.uint8).reshape(xa.size, -1)
            bv = yb.view(np.uint8).reshape(yb.size, -1)
            both_nan = (np.isnan(xa) & np.isnan(yb)).reshape(-1)
            if bool(((av != bv).any(axis=1) & ~both_nan).any()):
                return False
        else:
            if bool((xa != yb).any()):
                return False
    return True


def _first_diff(a: list[np.ndarray], b: list[np.ndarray]) -> dict:
    for i, (x, y) in enumerate(zip(a, b)):
        xa, yb = np.asarray(x), np.asarray(y)
        if xa.shape != yb.shape:
            return {"out": i, "kind": "shape", "seq_shape": list(xa.shape), "solo_shape": list(yb.shape)}
        if xa.dtype != yb.dtype:
            return {"out": i, "kind": "dtype", "seq_dtype": str(xa.dtype), "solo_dtype": str(yb.dtype)}
        if xa.size == 0:
            continue
        if xa.dtype.kind in "fc":
            av = xa.view(np.uint8).reshape(xa.size, -1)
            bv = yb.view(np.uint8).reshape(yb.size, -1)
            diff = (av != bv).any(axis=1) & ~(np.isnan(xa) & np.isnan(yb)).reshape(-1)
        else:
            diff = (xa != yb).reshape(-1)
        if diff.any():
            idx = int(np.flatnonzero(diff)[0])
            return {"out": i, "n_bad": int(diff.sum()), "n_total": int(xa.size), "where": idx,
                    "seq": xa.reshape(-1)[idx].item(), "solo": yb.reshape(-1)[idx].item()}
    return {}


def _run_sequence_subprocess(lib: str, op: str, cases: list[Case], dev: str = "gpu",
                             timeout: float = 120.0) -> Optional[list[np.ndarray]]:
    """Run `[c0, ..., c_{k-1}]` sequentially in a fresh subprocess and return the outputs of
    the last case, or None on error/timeout."""
    payload = base64.b64encode(pickle.dumps((lib, op, cases, dev))).decode("ascii")
    script = (
        "import base64, pickle, sys\n"
        "from airlean.fuzz import ops, core\n"
        "lib, op, cases, dev = pickle.loads(base64.b64decode(sys.argv[1]))\n"
        "spec = ops.get(lib, op)\n"
        "outs = None\n"
        "for c in cases:\n"
        "    outs, _ = core.run_device(spec, c, dev)\n"
        "with open(sys.argv[2], 'wb') as fh:\n"
        "    pickle.dump(outs, fh)\n"
    )
    env = dict(os.environ)
    pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{REPO}{os.pathsep}{pp}" if pp else str(REPO)
    with tempfile.TemporaryDirectory(prefix="airlean-callorder-") as tmp:
        out_path = Path(tmp) / "outs.pkl"
        try:
            r = subprocess.run([sys.executable, "-c", script, payload, str(out_path)],
                               env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
        if r.returncode != 0 or not out_path.exists():
            return None
        try:
            return pickle.loads(out_path.read_bytes())
        except Exception:  # noqa: BLE001
            return None


def _default_run_seq(spec: OpSpec, cases: list[Case], dev: str) -> Optional[list[np.ndarray]]:
    return _run_sequence_subprocess(spec.lib, spec.name, cases, dev=dev)


def write_two_call_repro(path: str, spec: OpSpec, case_a: Case, case_b: Case) -> str:
    """Write a standalone two-call repro script that runs `[op(pA); op(pB)]` vs fresh solo
    `op(pB)` and prints `REPRODUCED` (exit 0) if they differ, else `CLEAN` (exit 1)."""
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    blob = base64.b64encode(pickle.dumps((spec.lib, spec.name, case_a, case_b))).decode("ascii")
    body = f'''"""Standalone two-call call-order repro for {spec.lib}.{spec.name}.

Runs op(pA) then op(pB) in one process and compares the output of pB against op(pB) alone
in a fresh subprocess. Prints REPRODUCED if they differ bit-for-bit, else CLEAN.
"""
import base64
import pickle
import subprocess
import sys
import tempfile
from pathlib import Path

from airlean.fuzz import core, ops
from airlean.fuzz.call_order import _outputs_equal

PAYLOAD = {blob!r}


def _run_solo(lib, op, case_b):
    b64 = base64.b64encode(pickle.dumps((lib, op, case_b))).decode("ascii")
    code = (
        "import base64, pickle, sys; from airlean.fuzz import core, ops; "
        "lib, op, cb = pickle.loads(base64.b64decode(sys.argv[1])); "
        "outs, _ = core.run_device(ops.get(lib, op), cb, 'gpu'); "
        "open(sys.argv[2], 'wb').write(pickle.dumps(outs))"
    )
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "solo.pkl"
        r = subprocess.run([sys.executable, "-c", code, b64, str(p)], check=False)
        if r.returncode != 0 or not p.exists():
            return None
        return pickle.loads(p.read_bytes())


def main() -> int:
    lib, op, case_a, case_b = pickle.loads(base64.b64decode(PAYLOAD))
    spec = ops.get(lib, op)
    core.run_device(spec, case_a, "gpu")
    seq_outs, _ = core.run_device(spec, case_b, "gpu")
    solo_outs = _run_solo(lib, op, case_b)
    if solo_outs is None:
        print("ERROR")
        return 2
    if not _outputs_equal(seq_outs, solo_outs):
        print("REPRODUCED")
        return 0
    print("CLEAN")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
'''
    Path(path).write_text(body)
    return path


def _run_repro_fresh(path: str, timeout: float = 120.0) -> str:
    env = dict(os.environ)
    pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{REPO}{os.pathsep}{pp}" if pp else str(REPO)
    try:
        r = subprocess.run([sys.executable, path], env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
    return lines[-1] if lines else f"EXIT_{r.returncode}"


def check_pair(spec: OpSpec, case_a: Case, case_b: Case, *, outdir: str,
               atomic: Optional[bool] = None, run_seq=_default_run_seq,
               run_repro=_run_repro_fresh) -> Optional[dict]:
    """Compare `[op(case_a); op(case_b)]` against fresh solo `[op(case_b)]`.

    Returns None if they agree, or a finding dict whose tier (`CONFIRMED` or `SUSPECT`) is
    decided by Lean (`verdictcheck` `observed` `"call-order"`).
    """
    solo1 = run_seq(spec, [case_b], "gpu")
    seq1 = run_seq(spec, [case_a, case_b], "gpu")
    if solo1 is None or seq1 is None or _outputs_equal(seq1, solo1):
        return None

    # 3/3 fresh two-call runs must reproduce the identical polluted output
    reps = 1
    for _ in range(2):
        seq_i = run_seq(spec, [case_a, case_b], "gpu")
        if seq_i is not None and _outputs_equal(seq_i, seq1) and not _outputs_equal(seq_i, solo1):
            reps += 1

    # 2/2 fresh solo runs must be self-consistent (rules out nondeterminism on case_b)
    solo2 = run_seq(spec, [case_b], "gpu")
    solo_consistent = solo2 is not None and _outputs_equal(solo1, solo2)

    # CPU sequence control: `[op(case_a); op(case_b)]` on CPU must match CPU solo `[op(case_b)]`
    cpu_solo = run_seq(spec, [case_b], "cpu")
    cpu_seq = run_seq(spec, [case_a, case_b], "cpu")
    cpu_ok = cpu_solo is not None and cpu_seq is not None and _outputs_equal(cpu_seq, cpu_solo)

    fid = f"{spec.lib}-{spec.name}-{case_b.dtype}-callorder-{case_a.seed:x}-{case_b.seed:x}"[:120]
    repro_path = write_two_call_repro(os.path.join(outdir, "repros", fid + ".py"), spec, case_a, case_b)
    fresh = run_repro(repro_path)

    if atomic is None:
        from .runner import _atomic
        atomic = bool(_atomic(spec))
    specials = _has_specials(case_a) or _has_specials(case_b)
    obs = {
        "atomic": bool(atomic),
        "specials": bool(specials),
        "differs": True,
        "reps": reps,
        "solo_consistent": bool(solo_consistent),
        "cpu_ok": bool(cpu_ok),
        "fresh": fresh,
    }
    from airlean import seal
    from .runner import finalize_fuzz_record
    with seal.ensure_session() as (seal_log, _owned):
        ok, text = observed.decide("call-order", obs)
        diff = _first_diff(seq1, solo1)
        rec = {
            "id": fid,
            "tier": CONFIRMED if ok else SUSPECT,
            "kind": "call-order",
            "lib": spec.lib,
            "op": spec.name,
            "dtype": case_b.dtype,
            "seed": case_b.seed,
            "seed_a": case_a.seed,
            "case": case_b.describe()[:400],
            "case_a": case_a.describe()[:400],
            "mismatch": {"kind": "call-order", **diff},
            "repro": repro_path,
            "fresh_process": fresh,
            "details": {"source": "call-order", "lean": text, "obs": obs},
            "reason": (f"call-order state dependence: op(pA) then op(pB) differs from fresh op(pB) "
                       f"({reps}/3, cpu_ok={cpu_ok}, fresh={fresh})"),
            "hits": 1,
            "time": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        finalize_fuzz_record(rec, seal_log, source="call-order")
    return rec


def run(lib: str, specs: list, *, outdir: str, seed: int = 0, budget_s: float = 600.0,
        tag: str = "", log=print) -> list[dict]:
    """Fuzz loop for `--oracle call-order`: draw pairs `(pA, pB)` of the same op, run in-process
    first to filter cheaply, and verify any candidate with `check_pair`."""
    from .runner import make_case
    os.makedirs(outdir, exist_ok=True)
    rng = np.random.default_rng(seed)
    w = np.array([s.weight for s in specs], float)
    w /= w.sum()
    fpath = os.path.join(outdir, f"findings{tag}.jsonl")
    seen = set()
    recs = []
    t_end = time.time() + budget_s
    while time.time() < t_end:
        spec = specs[int(rng.choice(len(specs), p=w))]
        sa, sb = int(rng.integers(1 << 62)), int(rng.integers(1 << 62))
        try:
            ca = make_case(spec, sa, lib, "diff")
            cb = make_case(spec, sb, lib, "diff")
        except Exception:  # noqa: BLE001
            continue
        k = (spec.lib, spec.name, cb.dtype, "call-order")
        if k in seen:
            continue
        # Fast in-process screen: catch both overwrite-on-miss (b1 != b2) and insert-if-absent
        # (ca -> cb differs from cpu); only pay subprocess verification cost on a discrepancy.
        try:
            run_device(spec, ca, "gpu")
            b1, _ = run_device(spec, cb, "gpu")
            run_device(spec, ca, "gpu")
            b2, _ = run_device(spec, cb, "gpu")
            b_cpu, _ = run_device(spec, cb, "cpu")
        except Exception:  # noqa: BLE001
            continue
        if _outputs_equal(b1, b2) and _outputs_equal(b1, b_cpu):
            continue
        rec = check_pair(spec, ca, cb, outdir=outdir)
        if rec is not None:
            seen.add(k)
            recs.append(rec)
            with open(fpath, "a") as fh:
                fh.write(json.dumps(rec, default=str) + "\n")
            log(f"[{rec['tier'].upper()}] {rec['id']}: {rec['reason'][:240]}")
    return recs
