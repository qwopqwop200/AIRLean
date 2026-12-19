"""CONFIRMED from GPU observations alone (airlean/lean/observed.py, lean/AIRLean/Verdict/Observed.lean).

GPU-free. Lean alone decides: each producer's CONFIRMED evidence passes its rule in
verdictcheck, a failing condition makes the record SUSPECT, a missing verdictcheck is a tool
failure; and verdictcheck's answers to seeded random requests of every path equal the answers
recorded from the Python form of the rules while both ran (2026-12-14,
tests/fixtures/lean_observed_expected.json.gz). The Python form is gone; when the requests
change (a new path or generator), record the answers again from verdictcheck after checking
them by hand (`record_expected` below)."""
import gzip
import hashlib
import json
import math
import random
import sys
from pathlib import Path

import pytest
from test_fuzz_boundary import OK, WRONG, _fake_child, _sweep
from test_fuzz_tiers import KERNEL_ERR, _run_error, fake_runs  # noqa: F401  (fixture)

from airlean.dev import bench
from airlean.errors import ToolError
from airlean.fuzz import boundary as B
from airlean.fuzz import large_stride as LS
from airlean.lean import exe as leanexe
from airlean.lean import observed, verdict
from airlean.targets.ggml_audit.classify import Record

pytestmark = pytest.mark.lean
EXPECTED = Path(__file__).resolve().parents[1] / "fixtures" / "lean_observed_expected.json.gz"
PATHS = ["boundary-rows", "ggml", "gpu-error", "large-stride", "large-tensor", "metamorphic", "worker-crash"]


def test_check_leaves_other_tiers_alone(monkeypatch):
    monkeypatch.setattr(verdict, "ask", lambda reqs: pytest.fail("asked"))
    rec = {"tier": "suspect", "reason": "r"}
    observed.check(rec, "large-tensor", {"gpu": [True], "cpu": False})
    assert rec == {"tier": "suspect", "reason": "r"}


@pytest.mark.parametrize("tier", ["CONFIRMED", "confirmed"])
def test_check_keeps_or_demotes(monkeypatch, tier):
    good = {"gpu": [False, False, False], "cpu": True}
    rec = {"tier": tier, "reason": "r"}
    observed.check(rec, "large-tensor", good)
    assert rec["tier"] == tier and rec["details"]["lean"] == "verified: verdictcheck large-tensor"
    rec = {"tier": tier, "reason": "r"}
    observed.check(rec, "large-tensor", dict(good, cpu=None))
    assert rec["tier"] == ("SUSPECT" if tier.isupper() else "suspect")
    assert rec["details"] == {"lean": "refuted: cpu does not hold", "lean_tier": tier}
    assert rec["reason"] == "r; SUSPECT: Lean refuted: cpu does not hold"


def test_lean_failure_is_a_tool_failure(monkeypatch, tmp_path):
    """No verdictcheck, a crash, or an answer that rejects the request: ToolError (exit 4)."""
    good = {"gpu": [False, False, False], "cpu": True}
    monkeypatch.setattr(verdict, "ask", lambda reqs: [{"error": "bad request"}])
    with pytest.raises(ToolError, match="verdictcheck cannot decide the large-tensor observations: bad request"):
        observed.check({"tier": "confirmed"}, "large-tensor", good)
    monkeypatch.undo()

    def crash(*a, **kw):
        raise leanexe.LeanError("exit 3: boom")
    monkeypatch.setattr(leanexe, "run", crash)
    with pytest.raises(ToolError, match="verdictcheck failed .LeanError: exit 3: boom"):
        observed.check({"tier": "confirmed"}, "large-tensor", good)
    monkeypatch.setattr(leanexe, "BIN", tmp_path / "missing")
    with pytest.raises(ToolError, match="needs `lake exe verdictcheck`: no verdictcheck .run `airlean setup --lean`"):
        observed.check({"tier": "confirmed"}, "large-tensor", good)


# ----------------------------------------------------------------------------- the producers

def test_gpu_error(tmp_path, fake_runs):  # noqa: F811
    rec = _run_error(tmp_path, fake_runs, KERNEL_ERR, [KERNEL_ERR, KERNEL_ERR])
    assert rec["tier"] == "confirmed" and rec["details"]["lean"] == "verified: verdictcheck gpu-error"


DEAD_REPLAY = r'''
import json, os, signal, sys
a = sys.argv
if "--known" in a:
    print(json.dumps({"known": None}))
elif a[a.index("--dev") + 1] == "gpu":
    print("[metal::Device] Unable to load kernel k", flush=True)
    os.kill(os.getpid(), signal.SIGSEGV)
else:
    print(json.dumps({"error": None, "candidate": None}))
'''


def test_worker_crash(tmp_path):
    from airlean.fuzz import driver
    (tmp_path / "fake.py").write_text(DEAD_REPLAY)
    py = tmp_path / "py"
    py.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{tmp_path / "fake.py"}" "$@"\n')
    py.chmod(0o755)
    cur = {"lib": "mlx", "op": "add", "seed": 3, "oracle": "diff"}
    rec = driver.crash_triage(str(py), cur, str(tmp_path), "_t")
    assert rec["tier"] == "confirmed", rec["reason"]
    assert rec["details"]["lean"] == "verified: verdictcheck worker-crash"


GPU_DEAD = [[-11, "Segmentation fault"]] * 3


@pytest.mark.parametrize("cpu,clean", [
    ({"rc": 0, "tail": 'x\n{"error": null, "candidate": {"got": NaN, "exp": -Infinity}}\n'}, True),
    ({"rc": 0, "tail": '{"error": "boom"}\nnoise\n  {"error": null}  \r\n'}, True),
    ({"rc": 0, "tail": '{"error": null}\n{"error": "RuntimeError: x", "candidate": null}'}, False),
    ({"rc": 0, "tail": '{"error": null}\n{"error": null'}, False),        # the last JSON line is cut
    ({"rc": 0, "tail": '{"error": null} {"error": "x"}'}, False),    # a separator of splitlines
    ({"rc": 0, "tail": '{"error": null}\x0c{NaN: 1}'}, False),           # a NaN key is not JSON
    ({"rc": 0, "tail": '{"candidate": 1}'}, True),
    ({"rc": 0, "tail": "no result line"}, False),
    ({"rc": 1, "tail": '{"error": null}'}, False),
])
def test_worker_crash_cpu_line(cpu, clean):
    """Lean reads the CPU replay's result line itself (`driver._cpu_replay_clean`'s rule), NaN
    tokens included, and agrees with the Python form."""
    from airlean.fuzz import driver
    assert driver._cpu_replay_clean(cpu["rc"], cpu["tail"]) == clean
    q = {"gpu": GPU_DEAD, "cpu": cpu, "hung": False}
    assert observed.decide("worker-crash", q)[0] == clean


JSON_TEXTS = ['NaN', 'Infinity', '-Infinity', '[NaN, Infinity, -Infinity, "NaN", "a\\"NaN"]',
              '{"k": NaN, "NaN": [1, {"x": -Infinity}]}', '{NaN: 1}', '{"a": 1, NaN: 2}', '-NaN',
              '+Infinity', 'NaNx', '1NaN', '[NaN NaN]', '[Inf]', 'nan', '{"a": "\\\\"}', '[1, -0.5e-3, true, null]',
              '[1,]', '{"a": 1} x', '"\\u00e9 NaN"', '[-Infinity1]', '[NaN,]', '{"a":NaN}']


def test_verdictcheck_reads_python_json():
    """verdictcheck reads what Python's json.loads reads (NaN, Infinity, -Infinity as Python's
    str of the float, the form `verdict.jsonable` once sent) and refuses what it refuses."""
    def strf(x):
        if isinstance(x, float) and not math.isfinite(x):
            return str(x)
        if isinstance(x, list):
            return [strf(v) for v in x]
        return {k: strf(v) for k, v in x.items()} if isinstance(x, dict) else x

    def py(t):
        try:
            return True, strf(json.loads(t))
        except ValueError:
            return False, None
    lines = ['{"op": "echo", "value": ' + t + '}' for t in JSON_TEXTS]
    got = [json.loads(x) for x in leanexe.run("verdictcheck", lines)]
    for t, g in zip(JSON_TEXTS, got):
        ok, v = py(t)
        assert ("value" in g) == ok and g.get("value") == v, (t, g)
    # a real NaN in a request is the string "nan" to the rules
    q = {"op": "observed", "path": "ggml", "main": {"result": {"status": "ran", "mtl_vs_cpu": {"nmse": math.nan}}},
         "tol": 1e-3}
    assert math.isnan(verdict.jsonable([math.nan])[0])      # sent as Python writes it
    a, b = (json.loads(x) for x in leanexe.run("verdictcheck", [json.dumps(q), json.dumps(
        dict(q, main={"result": {"status": "ran", "mtl_vs_cpu": {"nmse": "nan"}}}))]))
    assert "error" not in a and a == b


def test_boundary_rows(monkeypatch):
    res = {("gpu", None): _sweep(dict(OK, R=100), dict(WRONG, R=200)), ("gpu", 200): _sweep(dict(WRONG, R=200)),
           ("gpu", 100): _sweep(dict(OK, R=100)), ("cpu", 200): _sweep(dict(OK, R=200))}
    monkeypatch.setattr(B, "child", _fake_child(res)[0])
    r = B.check_rows("py", "mlx", "add", 1, max_gb=1, preview=True)
    assert r["tier"] == "confirmed" and r["details"]["lean"] == "verified: verdictcheck boundary-rows"
    err = {"R": 200, "error": "RuntimeError: Unable to load kernel rope_single_large_float16"}
    res = {("gpu", None): _sweep(dict(OK, R=100), err), ("gpu", 200): _sweep(err),
           ("gpu", 100): _sweep(dict(OK, R=100)), ("cpu", 200): _sweep(dict(OK, R=200))}
    monkeypatch.setattr(B, "child", _fake_child(res)[0])
    assert B.check_rows("py", "mlx", "rope", 1, max_gb=1, preview=True)["tier"] == "confirmed"


def test_large_stride(monkeypatch):
    p = LS.PROBE_BY_NAME["compile_2d"]
    bad = {"gpu_ok": False, "cpu_ok": True, "copy_ok": True, "wrong_positions": [[0, 63, 0]]}
    runs = {"trigger": bad, "control": {"gpu_ok": True}, "same": {"gpu_ok": True}}
    monkeypatch.setattr(LS, "run_isolated", lambda python, name, mode, **kw: dict(
        runs[mode], mode=mode, L=1, limit=p.limit, max_row_offset=LS.geometry(p, mode).max_row_offset))
    f = LS.check_probe(p, "py")
    assert f["tier"] == "CONFIRMED" and f["details"]["lean"] == "verified: verdictcheck large-stride"
    # a trigger whose run says it stayed below the limit is no overflow
    monkeypatch.setattr(LS, "run_isolated", lambda python, name, mode, **kw: dict(
        runs[mode], mode=mode, L=1, limit=p.limit, max_row_offset=p.limit))
    f = LS.check_probe(p, "py")
    assert f["tier"] == "SUSPECT" and "do not straddle the limit" in f["reason"]


def test_large_tensor(monkeypatch):
    monkeypatch.setattr(bench, "_run", lambda argv, timeout: (
        0, "RESULT " + json.dumps(["'gpu'" not in argv[-1], "d", 1.0])))
    case = bench._large("X1", "X1", "memory", "mlx0325", "mlx", "t", 1.0)
    r = bench.run_large(case, 60)
    assert r.tier == "CONFIRMED" and r.findings[0]["lean"] == "verified: verdictcheck large-tensor"


def _rec(**kw):
    return Record(0, kw.pop("spec", ""), phases=kw.pop("phases", ["compare"]), **kw)


WRONG_RUN = {"status": "ran", "mtl_vs_cpu": {"nmse": 0.5}, "cpu_vs_cpuref": {"nmse": 0.0}}


def test_ggml():
    obs = lambda r: observed.ggml_obs(r, 5e-4, False)
    trig = "ADD|f32:64x2x1x1:o4294967360|f32:64x2x1x1:c"
    q = {"main": obs(_rec(result=WRONG_RUN, spec=trig)), "kind": "wrong",
         "again": obs(_rec(result=WRONG_RUN)), "control": obs(_rec(result=dict(WRONG_RUN, mtl_vs_cpu={"nmse": 1e-9})))}
    assert observed.decide("ggml", q) == (True, "verified: verdictcheck ggml")
    # Lean reads the large-offset case from the spec: its control must be ok
    bad = dict(q, control=q["again"])
    assert observed.decide("ggml", bad) == (False, "refuted: control ok does not hold")
    small = dict(bad, main=obs(_rec(result=WRONG_RUN, spec="ADD|f32:64x2x1x1:c|f32:64x2x1x1:c")))
    assert observed.decide("ggml", small)[0]
    crash = obs(_rec(phases=["mtl"], crash_sig=11, logs=["kernel_a"]))
    assert observed.decide("ggml", dict(q, main=crash, again=obs(_rec(phases=["mtl"], crash_sig=11)), kind="crash"))[0]
    # Lean reads the abort location from the message: the re-run must abort at the same line
    ab = lambda m, **kw: obs(_rec(phases=["mtl"], abort_msg=m, **kw))
    a = dict(q, kind="abort", main=ab("/x/ggml-metal-device.cpp:645: GGML_ASSERT(a) failed"))
    assert observed.decide("ggml", dict(a, again=ab("ggml-metal-device.cpp:645: GGML_ASSERT(b) failed")))[0]
    assert not observed.decide("ggml", dict(a, again=ab("ggml-metal-device.cpp:646: GGML_ASSERT(a) failed")))[0]
    # ... and a compute error's kernel from the logs
    ce = lambda logs: obs(_rec(result={"status": "mtl_fail", "why": "x"}, logs=logs))
    c = dict(q, kind="compute-error", main=ce(["x", "pipeline name = 'kernel_add_f32'"]))
    assert observed.decide("ggml", dict(c, again=ce(["kernel_add_f32 failed"])))[0]
    assert not observed.decide("ggml", dict(c, again=ce([])))[0]


ABORT_MSGS = ["ggml-metal-device.cpp:645: GGML_ASSERT(x) failed", "/a/b/ggml-metal-device.cpp:645: GGML_ASSERT(y) failed",
              "ggml-metal-device.cpp:646: GGML_ASSERT(x) failed", "ggml.c:12: x", "a b.cpp:1: x", "f.py:3: x",
              "f.cpp:3:x", "f.cpp:: x", ".cpp:3: x", "f.cpp:3: x\ny", "  f.mm:7: x  ", "no location", "f.cpp:٣: x",
              "dir/f.h:1: é"]
KERNEL_LOGS = [[], ["x"], ["compiling base = 'kernel_add'"], ["kernel_mul_mm_f16 failed"],
               ["a", "function 'kernel_mul_mm_f16' failed"], ["name = ''", "kernel_"], ["name = 'k é'"],
               ["base = 'kernel_add'"], ["kernel_mul_mm_f16é"], ["no", "kernel_x kernel_y"]]
SPECS = ["ADD|f32:64x2x1x1:o4294967360|f32:64x2x1x1:c", "ADD|f32:64x2x1x1:o2147483647|-",
         "MUL_MAT|f16:256x4x3x1:b2_1073741824|f32:256x1x1x1:c", "MUL_MAT|f16:256x2x3x1:b1_2147483648|-",
         "SUM|f32:536870913x1x1x1:c", "SUM|q4_0:4294967296x1x1x1:c", "SUM|f32:64x3:pad", "SUM|f32:64:b4_9999999999",
         "SUM|zz:536870913x1x1x1:c", "SUM|f32:6x:c", "SUM", "SUM|f32:536870912:c"]


def test_ggml_locations_and_large_offsets_are_python_s():
    """Lean's abort locations, kernels of the logs and large-offset flags against classify.py and
    cases.py: equal on ASCII text; otherwise Lean only refuses."""
    from airlean.targets.ggml_audit import cases as C
    from airlean.targets.ggml_audit.classify import abort_location, kernel_from_logs
    obs = lambda r: observed.ggml_obs(r, 5e-4, False)
    specs = SPECS + [c.spec() for c in C.generate()]
    reqs = [dict(op="observed", path="ggml", main=obs(_rec(spec=s)), control=None) for s in specs]
    ab = lambda m: obs(_rec(phases=["mtl"], abort_msg=m))
    ce = lambda logs: obs(_rec(result={"status": "mtl_fail", "why": "x"}, logs=logs))
    pairs = [("abort", ab(x), ab(y), abort_location(x)[0] == abort_location(y)[0], x + y)
             for x in ABORT_MSGS for y in ABORT_MSGS]
    pairs += [("compute-error", ce(x), ce(y), kernel_from_logs(x) == kernel_from_logs(y), "".join(x + y))
              for x in KERNEL_LOGS for y in KERNEL_LOGS]
    reqs += [dict(op="observed", path="ggml", kind=k, main=m, again=a) for k, m, a, _, _ in pairs]
    got = [json.loads(x)["missing"] for x in leanexe.run("verdictcheck", [json.dumps(r) for r in reqs])]
    for s, m in zip(specs, got):
        try:
            py = C.is_large_offset_trigger(C.parse_spec(s))
        except ValueError:
            py = True                   # Lean cannot read it either: a large-offset case
        lean = "control ok" in m
        assert lean == py or (lean and s == "SUM|zz:536870913x1x1x1:c"), s    # an unknown dense type
    for (k, _m, _a, py, text), m in zip(pairs, got[len(specs):]):
        lean = "same outcome again" not in m
        assert lean == py if text.isascii() else (py or not lean), (k, text)


# ----------------------------------------------------------------------------- expected answers

ERRS = [KERNEL_ERR, "RuntimeError: Unable to load function f", "RuntimeError: MTLCompiler: boom",
        "ValueError: unable to load kernel k", "RuntimeError: not supported: unable to load kernel",
        "RuntimeError: Unable to load Kernel k", "RuntimeError: İnternal assert failed",
        "RuntimeError: NYI: x", "RuntimeError: nyi failed assertion", "OverflowError: too big",
        "RuntimeError: boom", " my_mod.Err : failed to create pipeline", "€x: program_source:1:2", "",
        "RuntimeError: out of memory"]
TAILS = ["", "Unable to load kernel k", "out of memory", "Segmentation fault", "failed assertion"]
# the CPU replay's output whose result line reports no error (None) or one ("x")
CPU_TAIL = {None: 'log\n{"error": null, "candidate": {"got": NaN, "exp": 1.5}}\n',
            "x": '{"error": null}\n{"error": "x", "candidate": null}'}
NUMS = [0.0, 1e-9, 2.5e-05, 5e-4, 0.5, 1, "nan", "inf", None, True]


def _run(rng):
    r = {k: rng.choice(v) for k, v in (("gpu_ok", [True, False, None]), ("cpu_ok", [True, False, None]),
                                       ("copy_ok", [True, False]), ("wrong_positions", [[[0, 1]], [[0, 2]], []]),
                                       ("max_row_offset", [2 ** 31, 2 ** 31 - 1, 2 ** 32, None]),
                                       ("limit", [2 ** 31 - 1, 2 ** 32 - 1]), ("ok", [True, False, None]),
                                       ("wrong", [[], [{"row": 9}]]), ("first_diff", [9, 10, None]))
         if rng.random() < 0.8}
    if rng.random() < 0.15:
        r["error"] = rng.choice(ERRS)
    return r


def _cmp(rng):
    if rng.random() < 0.1:
        return None
    c = {"nmse": rng.choice(NUMS)}
    for k in ("nan_mismatch", "inf_mismatch", "size_mismatch"):
        if rng.random() < 0.1:
            c[k] = rng.choice([0, 1, True])
    return c


def _ggml_rec(rng, side):
    if rng.random() < 0.3:
        result = None
    else:
        result = {"status": rng.choice(["ran", "ran", "ran", "mtl_fail", "cpu_fail", "mtl_unsupported",
                                        "cpu_unsupported", "cpuref_fail", "x"]),
                  "why": rng.choice(["", "buffer allocation failed: x", "graph"]),
                  "mtl_vs_cpu": _cmp(rng), "cpu_vs_cpuref": _cmp(rng), "mtl_vs_cpu_rowsorted": _cmp(rng),
                  "cpu_vs_cpuref_rowsorted": _cmp(rng)}
        for k in ("guard_mtl", "guard_cpu", "guard_cpuref", "cpu_unwritten"):
            if rng.random() < 0.3:
                result[k] = rng.choice([0, 4, 1.5])
    return {"timed_out": rng.random() < 0.05, "phase": rng.choice(["build", "cpu", "cpuref", "mtl", "compare", ""]),
            "result": result, "abort_msg": side.choice(ABORT_MSGS) if rng.random() < 0.2 else "",
            "logs": side.choice(KERNEL_LOGS), "spec": "", "crash_sig": rng.choice([0, 0, 11, 6]),
            "returncode": rng.choice([None, -9, -15, -11, 1]), "rowset": rng.random() < 0.2,
            "cpu_check": None if rng.random() < 0.5 else {"cpu_vs_cpuref": _cmp(rng), "guard_cpu": rng.choice([0, 1])},
            "tol": rng.choice([1e-7, 5e-4, 0.0, 3.0517578125e-05])}


def random_request(rng, side):
    p = rng.choice(PATHS)
    if p == "gpu-error":
        e = rng.choice(ERRS)
        errs = [e] + [e if rng.random() < 0.7 else rng.choice(ERRS + [None]) for _ in range(rng.choice([1, 2, 2, 3]))]
        q = {"errors": errs, "kb_internal": rng.choice(["", "boom", "unable to"]),
             "cpu_error": rng.choice([None, None, "x"]), "fresh": rng.choice(["REPRODUCED", "NOT REPRODUCED", None])}
    elif p == "worker-crash":
        rc = rng.choice([-11, -10, -6, -9, -999, 0, 1])
        q = {"gpu": [[rc if rng.random() < 0.8 else rng.choice([-11, -6, 0]), rng.choice(TAILS)]
                     for _ in range(rng.choice([1, 3, 3, 3]))],
             "cpu": {"rc": rng.choice([0, 0, 1]), "tail": CPU_TAIL[rng.choice([None, None, "x"])]},
             "hung": rng.choice([False, False, True, None])}
    elif p == "metamorphic":
        q = {"relation_class": rng.choice(["exact", "exact", "round"]), "mismatch_kind": rng.choice(["value", "shape"]),
             "reps": rng.choice([1, 2, 3, 3, True]), "specials": rng.choice([False, True, None]),
             "cpu": rng.choice(["holds", "holds", "error: x", "violated (1/4)", "other"]),
             "wrong": rng.choice([[], [0], [1, 2]]), "fresh": rng.choice(["REPRODUCED", "REPRODUCED", "ERROR x"])}
    elif p == "boundary-rows":
        fail = rng.choice([dict(WRONG), {"error": rng.choice(ERRS)}])
        q = {"fail": fail, "again": dict(fail), "control": dict(OK), "cpu": dict(OK), "preview": True}
        for k in rng.sample(sorted(q), rng.choice([0, 1, 2])):
            q[k] = rng.choice([True, None]) if k == "preview" else _run(rng)
    elif p == "large-stride":
        t = {"gpu_ok": False, "cpu_ok": True, "wrong_positions": [[0, 1]], "max_row_offset": 2 ** 31, "limit": 2 ** 31 - 1}
        q = {"trigger": t, "control": dict(t, gpu_ok=True, max_row_offset=2 ** 31 - 1), "again": dict(t),
             "same": {"gpu_ok": True}, "landing": rng.choice([True, False])}
        for k in rng.sample(sorted(q), rng.choice([0, 1, 2])):
            q[k] = rng.choice([True, None]) if k == "landing" else _run(rng)
    elif p == "large-tensor":
        q = {"gpu": [rng.choice([False, False, True, None]) for _ in range(rng.choice([1, 3, 3]))],
             "cpu": rng.choice([True, True, False, None])}
    else:
        # the draws of the requests recorded before Lean computed the locations and the
        # large-offset flag (then sent as "location", "again_location", "large_offset")
        main = _ggml_rec(rng, side)
        kind, loc = rng.choice(["wrong", "crash", "abort", "ok"]), rng.choice(["a", "b"])
        again = main if rng.random() < 0.6 else _ggml_rec(rng, side)
        if rng.choice(["a", "b"]) == loc and again is not main:      # often the same location
            again = dict(again, abort_msg=main["abort_msg"] or again["abort_msg"], logs=main["logs"])
        large = rng.choice([True, False, None])
        main["spec"] = side.choice(SPECS[:4] if large else SPECS[4:])
        q = {"main": main, "kind": kind, "again": again, "control": rng.choice([None, _ggml_rec(rng, side)])}
    return verdict.jsonable(dict(q, op="observed", path=p))


def requests() -> list:
    rng, side = random.Random(20261214), random.Random(25)
    return [random_request(rng, side) for _ in range(6000)]


def _digest(reqs) -> str:
    return hashlib.sha256(json.dumps(reqs, sort_keys=True).encode()).hexdigest()[:16]


def record_expected(answers: list) -> None:
    """Write `answers` (one per request of `requests()`) as the expected ones."""
    reqs = requests()
    EXPECTED.write_bytes(gzip.compress(json.dumps(
        {"requests": _digest(reqs), "missing": [a["missing"] for a in answers]}).encode(), mtime=0))


def test_lean_answers_are_the_recorded_ones():
    reqs = requests()
    want = json.loads(gzip.decompress(EXPECTED.read_bytes()))
    assert want["requests"] == _digest(reqs), "the requests changed: record the expected answers again"
    lean = [json.loads(x) for x in leanexe.run("verdictcheck", [json.dumps(r) for r in reqs])]
    bad = [(r, a, m) for r, a, m in zip(reqs, lean, want["missing"])
           if a != {"confirmed": not m, "missing": m}]
    assert not bad, bad[:3]
    for p in PATHS:             # every path confirms some and refuses some
        got = {a["confirmed"] for r, a in zip(reqs, lean) if r["path"] == p}
        assert got == {True, False}, p
    # the documented model choice: Lean keeps a non-ASCII exception head, so it counts fewer runs
    # alike than the former Python form (which read both heads as "")
    q = {"op": "observed", "path": "gpu-error", "kb_internal": "", "cpu_error": None, "fresh": "REPRODUCED",
         "errors": ["€y: program_source:1", "€x: program_source:1", "€y: program_source:1"]}
    assert json.loads(leanexe.run("verdictcheck", [json.dumps(q)])[0])["missing"] == ["3/3"]


def test_fuzz_gate_requires_reps3_and_cpu_within():
    """FuzzGate.lean (op='observed', path='fuzz') requires reps == 3 and at least one
    element confirmed on GPU and within bound on CPU."""
    base = {
        "op": "observed",
        "path": "fuzz",
        "kind": "value",
        "dtype": "float32",
        "reps": 3,
        "cpu": "pass",
        "cpu32": "pass",
        "fresh": "REPRODUCED",
        "lean": [["confirmed", "within"]],
    }
    ok, bad_reps, bad_cpu_elem = verdict.ask([
        base,
        dict(base, reps=2),
        dict(base, lean=[["confirmed", "confirmed"]]),
    ])
    assert ok == {"confirmed": True, "missing": []}
    assert bad_reps["confirmed"] is False and "3/3" in bad_reps["missing"]
    assert bad_cpu_elem["confirmed"] is False and "lean element" in bad_cpu_elem["missing"]
