"""Tests for the call-order / cache-state fuzz oracle (#43 / C1)."""
from __future__ import annotations

from pathlib import Path

import numpy as np

from airlean import cli, observed
from airlean.fuzz import call_order, core, tolerance, triage
from airlean.fuzz.core import Case, OpSpec


def _make_case(op: str, seed: int, scale: float) -> Case:
    arr = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32)
    return Case(
        op=op,
        lib="mlx",
        dtype="float32",
        inputs={"x": arr},
        params={"scale": scale},
        seed=seed,
    )


def _cached_seq_runner(buggy: bool):
    """Simulate a fresh-process sequence runner with a per-process GPU kernel cache.

    When `buggy=True`, the GPU cache keys only on `(shape, dtype)` and omits `params['scale']`,
    so running `case_a` before `case_b` with the same shape and dtype reuses `case_a`'s scale.
    When `buggy=False`, the cache key includes `scale`. CPU is always cache-free.
    """
    def run_seq(_spec: OpSpec, cases: list[Case], dev: str) -> list[np.ndarray]:
        cache: dict[tuple, float] = {}
        out = None
        for c in cases:
            arr = c.inputs["x"]
            scale = float(c.params["scale"])
            if dev == "gpu":
                key = (arr.shape, str(arr.dtype)) if buggy else (arr.shape, str(arr.dtype), scale)
                if key not in cache:
                    cache[key] = scale
                eff = cache[key]
            else:
                eff = scale
            out = [arr * np.float32(eff)]
        return out

    return run_seq


def _dummy_spec(name: str = "scaled_add") -> OpSpec:
    def _ref(x, params, _case):
        return [x["x"].astype(np.float64) * float(params["scale"])]

    def _check(got, variants, case):
        return tolerance.cmp_float(got[0], variants[0][1][0], 1e-4, case.dtype)

    return OpSpec(
        name=name,
        lib="mlx",
        family="elem",
        gen=lambda _ctx: _make_case(name, 0, 1.0),
        call=lambda L, args, params, _dev, out=None: args["x"] * params["scale"],
        ref=_ref,
        check=_check,
        dtypes=("float32",),
    )


def test_call_order_buggy_fixed_cache_key_pair(tmp_path: Path):
    spec = _dummy_spec("cache_key_demo")
    case_a = _make_case(spec.name, 1, scale=2.0)
    case_b = _make_case(spec.name, 2, scale=5.0)

    buggy_rec = call_order.check_pair(
        spec,
        case_a,
        case_b,
        outdir=str(tmp_path / "buggy"),
        atomic=False,
        run_seq=_cached_seq_runner(buggy=True),
        run_repro=lambda _path: "REPRODUCED",
    )
    assert buggy_rec is not None
    assert buggy_rec["tier"] == "confirmed"
    assert buggy_rec["kind"] == "call-order"
    assert buggy_rec["fresh_process"] == "REPRODUCED"
    assert Path(buggy_rec["repro"]).is_file()
    assert "verdictcheck call-order" in buggy_rec["details"]["lean"]

    fixed_rec = call_order.check_pair(
        spec,
        case_a,
        case_b,
        outdir=str(tmp_path / "fixed"),
        atomic=False,
        run_seq=_cached_seq_runner(buggy=False),
        run_repro=lambda _path: "CLEAN",
    )
    assert fixed_rec is None


def test_call_order_verdictcheck_rejects_incomplete_observations():
    base = {
        "atomic": False,
        "specials": False,
        "differs": True,
        "reps": 3,
        "solo_consistent": True,
        "cpu_ok": True,
        "fresh": "REPRODUCED",
    }
    ok, text = observed.decide("call-order", base)
    assert ok is True
    assert "verdictcheck call-order" in text

    for field, bad_val in [
        ("atomic", True),
        ("specials", True),
        ("differs", False),
        ("reps", 2),
        ("solo_consistent", False),
        ("cpu_ok", False),
        ("fresh", "CLEAN"),
    ]:
        bad = dict(base)
        bad[field] = bad_val
        ok_bad, _ = observed.decide("call-order", bad)
        assert ok_bad is False, f"expected call-order to reject {field}={bad_val!r}"


def test_triage_state_dependent_promotes_via_call_order(tmp_path: Path, monkeypatch):
    """A failure that vanishes in a fresh solo repro ('state-dependent?') is promoted to
    CONFIRMED when the prior case + current case pass the two-call call-order oracle."""
    spec = _dummy_spec("state_dep_op")
    case_a = _make_case(spec.name, 10, scale=2.0)
    case_b = _make_case(spec.name, 20, scale=5.0)

    # Stateful in-process GPU cache: case_a primes the cache with scale=2.0, so case_b gets 2*x
    # instead of 5*x in-process, while CPU and a fresh solo repro of case_b are CLEAN.
    gpu_cache: dict[tuple, float] = {}

    def _run_device(_sp: OpSpec, c: Case, dev: str, *_a, **_kw):
        arr = c.inputs["x"]
        if dev == "gpu":
            k = (arr.shape, str(arr.dtype))
            if k not in gpu_cache:
                gpu_cache[k] = float(c.params["scale"])
            eff = gpu_cache[k]
        else:
            eff = float(c.params["scale"])
        return [arr * np.float32(eff)], None

    monkeypatch.setattr(core, "run_device", _run_device)
    monkeypatch.setattr(triage, "run_device", _run_device, raising=False)

    # Prime the buggy in-process cache with case_a
    _run_device(spec, case_a, "gpu")
    res_b = core.evaluate(spec, case_b)
    assert res_b.mismatches, "expected mismatch from polluted in-process cache"

    monkeypatch.setattr(triage, "run_repro_fresh", lambda _p: "CLEAN")
    orig_check_pair = call_order.check_pair

    def _patched_check_pair(sp, ca, cb, *, outdir, **kw):
        return orig_check_pair(
            sp,
            ca,
            cb,
            outdir=outdir,
            atomic=False,
            run_seq=_cached_seq_runner(buggy=True),
            run_repro=lambda _p: "REPRODUCED",
        )

    monkeypatch.setattr(call_order, "check_pair", _patched_check_pair)
    monkeypatch.setattr(triage, "write_repro", lambda p, *_a, **_kw: str(p))

    tri = triage.Triage(str(tmp_path), log=lambda _s: None)
    tri.record_case(spec, case_a)
    rec = tri.run(spec, case_b, res_b)
    assert rec is not None
    assert rec["tier"] == "confirmed"
    assert "confirmed by two-call call-order oracle" in rec["reason"]
    assert "verdictcheck call-order" in rec["details"]["lean_gate"]


def test_cli_accepts_call_order_oracle():
    args = cli.build_parser().parse_args(["fuzz", "--lib", "mlx", "--oracle", "call-order"])
    assert args.oracle == "call-order"
