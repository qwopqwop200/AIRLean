"""Triage gate for target harness functional candidates (`airlean/targets/triage.py`,
`AIRLean.Verdict.Observed.harness` / `gpuError`). GPU-free."""
from __future__ import annotations

import pytest

from airlean.dispatch import CONFIRMED, SUSPECT
from airlean.targets import common
from airlean.targets.triage import triage_case, triage_rows


def _make_runner(reps3, cpu_row, fresh_row, *, rc3=0, rc_cpu=0, rc_fresh=0):
    def runner(module, python, cid, *, device="gpu", repeat=1, timeout=120.0):
        if device == "cpu":
            return rc_cpu, ([cpu_row] if cpu_row is not None else [])
        if repeat == 3:
            return rc3, list(reps3)
        return rc_fresh, ([fresh_row] if fresh_row is not None else [])
    return runner


def test_exact_mismatch_confirmed_by_verdictcheck():
    row = {"case": "dtype=float32/kind=argtie/n=1/op=argmax", "status": "mismatch",
           "exact": True, "specials": False, "detail": ["call 0: compiled [1030] cpu [7]"]}
    runner = _make_runner([row, row, row], {"status": "ok"}, row)
    got = triage_case("airlean.targets.inductor", "python", row, runner=runner)
    assert got["tier"] == CONFIRMED
    assert got["triage"]["path"] == "harness"
    assert got["triage"]["lean"] == "verified: verdictcheck harness"


@pytest.mark.parametrize("override,missing", [
    ({"exact": False}, "exact comparison"),
    ({"specials": True}, "finite inputs"),
])
def test_non_exact_or_special_mismatch_stays_suspect(override, missing):
    row = {"case": "c", "status": "mismatch", "exact": True, "specials": False, "detail": ["d"], **override}
    runner = _make_runner([row, row, row], {"status": "ok"}, row)
    got = triage_case("airlean.targets.mlx_jit", "python", row, runner=runner)
    assert got["tier"] == SUSPECT
    assert missing in got["triage"]["lean"]


def test_flaky_or_cpu_failing_or_non_fresh_mismatch_stays_suspect():
    row = {"case": "c", "status": "mismatch", "exact": True, "specials": False, "detail": ["d"]}
    ok = {"case": "c", "status": "ok"}
    other = {"case": "c", "status": "mismatch", "exact": True, "specials": False, "detail": ["other"]}

    # 2/3 flaky
    got = triage_case("m", "py", row, runner=_make_runner([row, ok, row], ok, row))
    assert got["tier"] == SUSPECT and "3/3" in got["triage"]["lean"]

    # detail changed across runs
    got = triage_case("m", "py", row, runner=_make_runner([row, other, row], ok, row))
    assert got["tier"] == SUSPECT and "3/3" in got["triage"]["lean"]

    # CPU also mismatched
    got = triage_case("m", "py", row, runner=_make_runner([row, row, row], row, row))
    assert got["tier"] == SUSPECT and "cpu" in got["triage"]["lean"]

    # Fresh process clean
    got = triage_case("m", "py", row, runner=_make_runner([row, row, row], ok, ok))
    assert got["tier"] == SUSPECT and "fresh" in got["triage"]["lean"]


def test_internal_compile_error_confirmed_by_verdictcheck():
    err = "InductorError: SyntaxError: failed to compile | program_source:6665:60: error: use of undeclared identifier 'tmp0'"
    row = {"case": "dtype=float32/kind=misc/n=0/op=const_sum_big", "status": "error", "error": err}
    runner = _make_runner([row, row, row], {"status": "ok"}, row)
    got = triage_case("airlean.targets.inductor", "python", row, runner=runner)
    assert got["tier"] == CONFIRMED
    assert got["triage"]["path"] == "gpu-error"
    assert got["triage"]["lean"] == "verified: verdictcheck gpu-error"


def test_rejection_or_cpu_error_stays_suspect():
    rej = {"case": "c", "status": "error", "error": "NotImplementedError: op not supported on MPS"}
    got = triage_case("m", "py", rej, runner=_make_runner([rej, rej, rej], {"status": "ok"}, rej))
    assert got["tier"] == SUSPECT and "internal" in got["triage"]["lean"]

    internal = {"case": "c", "status": "error", "error": "RuntimeError: program_source:1:1: error: bad"}
    got = triage_case("m", "py", internal, runner=_make_runner([internal, internal, internal], internal, internal))
    assert got["tier"] == SUSPECT and "cpu" in got["triage"]["lean"]


def test_triage_rows_leaves_ok_untouched():
    ok_row = {"case": "ok1", "status": "ok"}
    bad_row = {"case": "bad1", "status": "mismatch", "exact": True, "specials": False, "detail": ["x"]}
    runner = _make_runner([bad_row, bad_row, bad_row], {"status": "ok"}, bad_row)
    res = triage_rows("m", "py", [ok_row, bad_row], runner=runner)
    assert res[0] == ok_row
    assert res[1]["tier"] == CONFIRMED


def test_exact_case_avoids_prefix_collision():
    ap = common.parser()
    a = ap.parse_args(["--exact-case", "dtype=float32/kind=misc/n=0/op=const_sum_big"])
    cases = [
        ("dtype=float32/kind=misc/n=0/op=const_sum_big", {}),
        ("dtype=float32/kind=misc/n=0/op=const_sum_big_int", {}),
    ]
    assert [c[0] for c in common.select(ap, a, cases)] == ["dtype=float32/kind=misc/n=0/op=const_sum_big"]
