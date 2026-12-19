"""Promotion rules of the fuzz triage (airlean/fuzz/triage.py) and the known-bug signatures added
for the recall benchmark. CPU only: device runs are replaced by hand-made results, so each test
checks the rule itself (allowlist / denylist, 3/3, CPU, fresh process, float64 arbiter)."""
import json
import math
import os
import py_compile
import subprocess
import sys
import time
from dataclasses import replace

import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from airlean.fuzz import triage as T  # noqa: E402
from airlean.fuzz.core import Case, EvalResult, OpSpec, compute_refs, exact_outputs  # noqa: E402
from airlean.fuzz.ops import registry  # noqa: E402
from airlean.fuzz.tolerance import Mismatch  # noqa: E402


# ----------------------------------------------------------------------------- 1. error classes

ALLOWED = [
    "RuntimeError: [metal::Device] Unable to load kernel foo_float32_bm1_bn2",
    "RuntimeError: [metal::Device] Unable to load kernel bar_float32_bq32\n"
    "Threadgroup memory size (65536) exceeds the maximum threadgroup memory allowed (32768)",
    "RuntimeError: [metal::Device] Unable to load function foo_bar",
    "RuntimeError: Failed to create pipeline state object, error: Error Domain=AGXMetalG16X Code=3",
    "RuntimeError: Failed to create function state object for: foo_kernel_float",
    "RuntimeError: Failed to create indexing library, error: MTLCompiler: Compilation failed",
    "RuntimeError: program_source:12:3: error: use of undeclared identifier 'tmp0'",
    "RuntimeError: t.dim() == 2 INTERNAL ASSERT FAILED at \"aten/src/ATen/native/mps/Foo.mm\":42, "
    "please report a bug to PyTorch.",
    "RuntimeError: -[MPSNDArray initWithDevice:descriptor:]:123: failed assertion `[MPSNDArray] shape'",
]
DENIED = [
    "NotImplementedError: The operator 'aten::foo' is not currently implemented for the MPS device",
    "RuntimeError: \"tensor_cpu\" not implemented for 'Half'",
    "RuntimeError: Unable to load kernel x: float64 is not supported on MPS",
    "ValueError: [metal::Device] Unable to load kernel argmax_float64",       # a ValueError is a rejection
    "TypeError: Unable to load kernel: bad argument",
    "RuntimeError: MPS backend out of memory (MPS allocated: 1.2 GB)",
    "RuntimeError: Failed to create pipeline: Insufficient Memory (kIOGPUCommandBufferCallbackErrorOutOfMemory)",
    "RuntimeError: [Foo] NYI: bar",
    "RuntimeError: std::bad_alloc",
    "MemoryError: Unable to allocate 64 GiB",
]
UNKNOWN = [
    "RuntimeError: [foo] the kernels do not produce a bar; the baz path needs another kernel.",
    "RuntimeError: some other library error",
    "AssertionError: ",
]


@pytest.mark.parametrize("err", ALLOWED)
def test_allowlisted_errors_are_internal(err):
    assert T.classify_gpu_error(err)[0] == T.INTERNAL


@pytest.mark.parametrize("err", DENIED)
def test_denylisted_errors_are_rejections(err):
    assert T.classify_gpu_error(err)[0] == T.REJECTION


@pytest.mark.parametrize("err", UNKNOWN)
def test_other_errors_are_unknown(err):
    assert T.classify_gpu_error(err)[0] == T.UNKNOWN


def test_known_internal_error_text_needs_the_signature_and_loses_to_the_denylist():
    kb = T.KnownBug("x", "mlx", ("foo",), "t", "u", lambda case, m, info: True, kinds=("crash",),
                    internal_error="the kernels do not produce a bar")
    err = UNKNOWN[0]
    assert T.classify_gpu_error(err, kb=kb) == (T.INTERNAL, kb.internal_error)
    assert T.classify_gpu_error(err)[0] == T.UNKNOWN
    assert T.classify_gpu_error("RuntimeError: [Foo] NYI: bar", kb=kb)[0] == T.REJECTION
    assert T.classify_gpu_error("ValueError: " + kb.internal_error, kb=kb)[0] == T.REJECTION


def test_signals():
    assert T.classify_gpu_error("Segmentation fault", signal=11) == (T.INTERNAL, "SIGSEGV")
    assert T.classify_gpu_error("", signal=-10) == (T.INTERNAL, "SIGBUS")
    assert T.classify_gpu_error("failed assertion `x'\nAbort trap", signal=6) == (T.INTERNAL, "SIGABRT")
    # an abort after an allocation failure is out-of-memory; SIGKILL (OOM killer) is never internal
    assert T.classify_gpu_error("libc++abi: terminating due to uncaught exception of type std::bad_alloc",
                                signal=6)[0] == T.REJECTION
    assert T.classify_gpu_error("", signal=9)[0] == T.UNKNOWN


def test_driver_cpu_replay_must_not_raise():
    from airlean.fuzz.driver import _cpu_replay_clean
    assert _cpu_replay_clean(0, 'warning\n{"error": null, "candidate": null}\n')
    assert not _cpu_replay_clean(0, '{"error": "RuntimeError: x", "candidate": null}')
    assert not _cpu_replay_clean(-11, "")
    assert not _cpu_replay_clean(0, "no json")


def test_workers_do_not_inherit_precision_knobs(monkeypatch):
    """The oracles' bounds assume default precision, so the shell's TF32 /
    fast-math settings never reach a fuzz worker (driver and large-stride probes)."""
    from airlean.fuzz import large_stride
    from airlean.fuzz.driver import PRECISION_ENV, child_env
    from airlean.paths import REPO
    assert {"MLX_ENABLE_TF32", "PYTORCH_MPS_FAST_MATH"} <= set(PRECISION_ENV)
    for k in PRECISION_ENV:
        monkeypatch.setenv(k, "1")
    monkeypatch.setenv("MLX_METAL_FAST_SYNCH", "1")
    monkeypatch.setenv("PYTHONPATH", "/x")
    e = child_env()
    assert not set(PRECISION_ENV) & set(e)
    assert e["MLX_METAL_FAST_SYNCH"] == "1" and e["PYTHONPATH"] == str(REPO) + os.pathsep + "/x"
    seen = {}

    def run(cmd, **kw):
        seen.update(kw)
        return type("CP", (), {"stdout": "RESULT {}\n", "returncode": 0, "stderr": ""})()
    monkeypatch.setattr(subprocess, "run", run)
    assert large_stride.run_isolated("py", "p", "trigger") == {}
    assert not set(PRECISION_ENV) & set(seen["env"])


@pytest.mark.parametrize("limit, waits", [("", 0), ("0", 0), ("200", 0), ("10", 2)])
def test_fuzz_children_wait_on_the_one_load_limit(monkeypatch, limit, waits):
    """A fuzz child (driver.result_child: large-stride probes, boundary rows) waits only while the
    load is above AIRLEAN_MAX_LOAD; unset or 0 means no waiting."""
    from airlean.fuzz import large_stride
    from airlean.loadwait import ENV
    monkeypatch.setenv(ENV, limit)
    loads, slept = [40.0, 40.0, 5.0], []
    monkeypatch.setattr(os, "getloadavg", lambda: (loads.pop(0) if len(loads) > 1 else loads[0],) * 3)
    monkeypatch.setattr(time, "sleep", slept.append)
    monkeypatch.setattr(subprocess, "run", lambda cmd, **kw: type("CP", (), {"stdout": "RESULT {}\n", "returncode": 0,
                                                                             "stderr": ""})())
    assert large_stride.run_isolated("py", "p", "trigger") == {}
    assert len(slept) == waits


# ----------------------------------------------------------------------------- 2. GPU exception path

def _fake_spec(lib="mlx", name="fake_op"):
    return OpSpec(name, lib, "fake", gen=None, call=None, ref=lambda x, p, c: [x["x"]],
                  check=lambda got, variants, case: [], code="x")


def _fake_case(lib="mlx", name="fake_op"):
    return Case(name, lib, "float32", {"x": np.arange(4, dtype=np.float32)})


@pytest.fixture
def fake_runs(monkeypatch):
    """Replace device runs: state['gpu'] is a list of GPU errors (None = runs cleanly) consumed
    run by run, state['cpu'] the CPU error, state['fresh'] the fresh-process verdict."""
    state = {"gpu": [], "cpu": None, "fresh": "REPRODUCED", "fresh_calls": 0}

    def evaluate(spec, case, dev="gpu", sentinel=True, variants=None):
        if dev == "cpu":
            return EvalResult([], error=state["cpu"], outputs=[case.inputs["x"]])
        e = state["gpu"].pop(0) if state["gpu"] else None
        return EvalResult([], error=e, outputs=None if e else [case.inputs["x"]])

    def fresh(path, timeout=900):
        state["fresh_calls"] += 1
        return state["fresh"]
    monkeypatch.setattr(T, "evaluate", evaluate)
    monkeypatch.setattr(T, "run_repro_fresh", fresh)
    monkeypatch.setattr(T, "versions", lambda lib: {lib: "0.0.0"})
    monkeypatch.setattr(T.Triage, "_version", lambda self, lib: "0.0.0")
    return state


def _run_error(tmp_path, state, err, gpu_more, cpu=None, fresh="REPRODUCED"):
    state["gpu"] = list(gpu_more)
    state["cpu"] = cpu
    state["fresh"] = fresh
    tri = T.Triage(str(tmp_path), log=lambda s: None)
    return tri.run(_fake_spec(), _fake_case(), EvalResult([], error=err))


KERNEL_ERR = "RuntimeError: [metal::Device] Unable to load kernel v_ArcSinhcomplex64complex64"


def test_internal_error_3_of_3_cpu_ok_fresh_is_confirmed(tmp_path, fake_runs):
    rec = _run_error(tmp_path, fake_runs, KERNEL_ERR, [KERNEL_ERR, KERNEL_ERR])
    assert rec["tier"] == "confirmed", rec["reason"]
    assert rec["reproductions"] == "3/3" and rec["fresh_process"] == "REPRODUCED"
    assert rec["error_class"] == T.INTERNAL and rec["error_token"] == "unable to load kernel"
    assert os.path.exists(rec["repro"])
    py_compile.compile(rec["repro"], doraise=True)
    text = open(rec["repro"]).read()
    assert "EXPECT_TEXT = 'unable to load kernel'" in text and "EXPECT_TYPE = 'RuntimeError'" in text


def test_internal_error_not_reproduced_in_fresh_process_is_suspect(tmp_path, fake_runs):
    rec = _run_error(tmp_path, fake_runs, KERNEL_ERR, [KERNEL_ERR, KERNEL_ERR], fresh="NOT REPRODUCED")
    assert rec["tier"] == "suspect" and rec["fresh_process"] == "NOT REPRODUCED"


def test_internal_error_2_of_3_is_suspect(tmp_path, fake_runs):
    other = "RuntimeError: something else entirely"
    rec = _run_error(tmp_path, fake_runs, KERNEL_ERR, [KERNEL_ERR, other])
    assert rec["tier"] == "suspect" and rec["reproductions"] == "2/3"
    assert fake_runs["fresh_calls"] == 0


def test_error_on_both_backends_is_dropped(tmp_path, fake_runs):
    assert _run_error(tmp_path, fake_runs, KERNEL_ERR, [KERNEL_ERR, KERNEL_ERR], cpu=KERNEL_ERR) is None


@pytest.mark.parametrize("err", DENIED + UNKNOWN[1:])
def test_rejections_and_unknown_errors_are_never_confirmed(tmp_path, fake_runs, err):
    rec = _run_error(tmp_path, fake_runs, err, [err, err])
    assert rec is None or rec["tier"] == "suspect"
    assert fake_runs["fresh_calls"] == 0


def test_gpu_error_that_disappears_is_not_a_crash_finding(tmp_path, fake_runs):
    assert _run_error(tmp_path, fake_runs, KERNEL_ERR, [None]) is None


# ----------------------------------------------------------------------------- 3. float64 arbiter

def _remainder_case(x, y, dtype="float32"):
    return Case("remainder", "torch", dtype, {"x": np.asarray(x, np.float32), "y": np.asarray(y, np.float32)})


def _formula(x, y):          # pytorch#200266: x - y * floor(x / y) in float32
    with np.errstate(all="ignore"):
        x, y = np.float32(x), np.float32(y)
        return (x - y * np.floor(x / y)).astype(np.float32)


@pytest.fixture
def remainder_runs(monkeypatch):
    """GPU = the float32 floor formula; CPU = the float64 reference, except on the elements whose
    x is a key of state['cpu_wrong'] (x value -> CPU output), so sub-cases keep the CPU errors."""
    spec = registry()[("torch", "remainder")]
    state = {"cpu_wrong": {}}

    def evaluate(spec_, case, dev="gpu", sentinel=True, variants=None):
        x, y = np.broadcast_arrays(case.logical("x"), case.logical("y"))
        if dev == "gpu":
            out = _formula(x, y)
        else:
            out = np.asarray(compute_refs(spec_, case)[0][1][0], np.float32).copy()
            for xv, v in state["cpu_wrong"].items():
                out[x == np.float32(xv)] = v
        refs = compute_refs(spec_, case)
        return EvalResult(spec_.check([out], refs, case), outputs=[out], refs=refs[0][1])
    monkeypatch.setattr(T, "evaluate", evaluate)
    monkeypatch.setattr(T, "run_repro_fresh", lambda path, timeout=900: "REPRODUCED")
    monkeypatch.setattr(T, "versions", lambda lib: {lib: "2.15.0"})
    monkeypatch.setattr(T.Triage, "_version", lambda self, lib: "2.15.0")
    return spec, state, evaluate


def test_remainder_spec_has_a_float64_reference():
    reg = registry()
    assert reg[("torch", "remainder")].ref_float64 and reg[("mlx", "exp")].ref_float64
    assert not reg[("torch", "max_pool3d")].ref_float64 and not reg[("mlx", "sdpa")].ref_float64


def test_arbiter_confirms_gpu_only_special_values(tmp_path, remainder_runs):
    spec, state, evaluate = remainder_runs
    # element 0: x/y overflows (GPU -inf, CPU NaN: both wrong); element 1: infinite divisor
    # (GPU NaN, CPU right); elements 2-3 ordinary
    c = _remainder_case([6.0e11, -1.5, 7.0, 2.0], [1e-30, np.inf, 3.0, 5.0])
    state["cpu_wrong"] = {6.0e11: np.nan}
    res = evaluate(spec, c)
    assert T.candidate(res.mismatches).kind == "special"
    rc = evaluate(spec, c, dev="cpu")
    assert T.candidate(rc.mismatches) is not None          # rule (d) alone refuses
    arb = T.arbiter_subset(spec, c, res, rc)
    assert arb is not None and arb.n_cpu_bad == 1 and arb.n_gpu_only == 1
    assert arb.case.logical("y").tolist() == [np.inf]
    rec = T.Triage(str(tmp_path), log=lambda s: None).run(spec, c, res)
    # Lean: torch.remainder is Python's modulus, -1.5 % inf == inf, so NaN is wrong (and the
    # CPU's inf right)
    assert rec["details"]["lean"].startswith("verified: the GPU value is not Python's modulus"), rec["reason"]
    assert rec["tier"] == "confirmed"
    assert rec["known"] == "pytorch#200266" and "float64 reference arbiter" in rec["reason"]
    assert rec["arbiter"]["n_cpu_bad"] == 1 and "[4]" in rec["original_case"]


def test_arbiter_keeps_suspect_when_both_backends_are_wrong(tmp_path, remainder_runs):
    spec, state, evaluate = remainder_runs
    c = _remainder_case([6.0e11, -1.5, 7.0], [1e-30, np.inf, 3.0])
    state["cpu_wrong"] = {6.0e11: np.nan, -1.5: 5.0}                # the CPU is wrong on both special elements
    res = evaluate(spec, c)
    rc = evaluate(spec, c, dev="cpu")
    assert T.arbiter_subset(spec, c, res, rc) is None
    rec = T.Triage(str(tmp_path), log=lambda s: None).run(spec, c, res)
    assert rec["tier"] == "suspect" and "CPU backend shows" in rec["reason"]


def test_arbiter_needs_a_float64_reference(remainder_runs):
    spec, state, evaluate = remainder_runs
    from dataclasses import replace
    c = _remainder_case([6.0e11, -1.5], [1e-30, np.inf])
    state["cpu_wrong"] = {6.0e11: np.nan}
    res, rc = evaluate(spec, c), evaluate(spec, c, dev="cpu")
    assert T.arbiter_subset(spec, c, res, rc) is not None
    assert T.arbiter_subset(replace(spec, ref_float64=False), c, res, rc) is None


def test_subset_case_broadcasts_inputs():
    c = Case("add", "mlx", "float32", {"x": np.arange(6, dtype=np.float32).reshape(2, 3),
                                       "y": np.array([10, 20, 30], np.float32)})
    s = T.subset_case(c, [1, 5])
    assert s.logical("x").tolist() == [1.0, 5.0] and s.logical("y").tolist() == [20.0, 30.0]


def test_elementwise_shrink_takes_the_samples_in_the_broadcast_shape():
    """The element-wise shrinker indexes the output (broadcast) shape, also when the first input
    is the one that is broadcast."""
    spec = registry()[("mlx", "add")]
    c = Case("add", "mlx", "float32", {"x": np.array([[10, 20, 30]], np.float32),
                                       "y": np.arange(6, dtype=np.float32).reshape(2, 3)})
    m = Mismatch("value", where=[1, 2], sample=[((1, 2), 0.0, 0.0), ((0, 1), 0.0, 0.0)])
    subs = {s.tag: s for s in T.shrink_candidates(spec, c, m)}
    one, two = subs["+subset1"], subs["+subset2"]
    assert one.logical("x").tolist() == [30.0] and one.logical("y").tolist() == [5.0]
    assert two.logical("x").tolist() == [30.0, 20.0] and two.logical("y").tolist() == [5.0, 1.0]


# ----------------------------------------------------------------------------- 4. signatures

def _m(kind, samples, **kw):
    return Mismatch(kind, sample=[tuple(s) for s in samples], **kw)


def test_sig_shifts_o1_and_mlx4694():
    x = np.array([346588603, 5], np.int32)
    y = np.array([32, 3], np.int32)
    c = Case("right_shift", "torch", "int32", {"x": x, "y": y})
    big = _m("exact", [((0,), 346588603, 0)])
    small = _m("exact", [((1,), 7, 0)])
    assert T.known_bug("torch", "right_shift", c, big, "2.15.0").id == "O1"
    assert T.known_bug("torch", "right_shift", c, small, "2.15.0") is None
    cm = Case("right_shift", "mlx", "int32", {"x": x, "y": y})
    assert T.known_bug("mlx", "right_shift", cm, big, "0.32.4").id == "mlx#4694"
    assert T.known_bug("mlx", "right_shift", cm, big, "0.32.5") is None


def test_sig_mlx_4755_4775_4780():
    a = Case("any", "mlx", "int8", {"x": np.ones(8193, np.int8)}, params={"axis": None, "keepdims": True})
    assert T.known_bug("mlx", "any", a, _m("exact", [((0,), False, True)]), "0.32.4").id == "mlx#4755"
    assert T.known_bug("mlx", "any", a, _m("exact", [((0,), False, True)]), "0.32.5") is None
    af = Case("any", "mlx", "float32", {"x": np.ones(8193, np.float32)}, params={"axis": None, "keepdims": True})
    assert T.known_bug("mlx", "any", af, _m("exact", [((0,), False, True)]), "0.32.4") is None
    w = np.ones((2, 256), np.float32)
    w[1, 128:] = -1.0
    q = Case("quantize", "mlx", "float32", {"w": w}, params={"group_size": 128, "bits": 6})
    assert T.known_bug("mlx", "quantize", q, _m("value", [((1, 130), -1.003, -1.0, 1e-4)]), "0.32.4").id == "mlx#4775"
    assert T.known_bug("mlx", "quantize", q, _m("value", [((1, 3), 1.003, 1.0, 1e-4)]), "0.32.4") is None
    # expm1: x = 88.7 -> j = 128, result too large by (expm1 + 1) * 128 * 1.4286e-6
    x = np.array([88.7, 7.326186, 0.1], np.float32)
    e = np.expm1(x.astype(np.float64))
    bad = e * (1 + np.array([128, 11, 0]) * 1.42860677e-6)
    c = Case("expm1", "mlx", "float32", {"x": x})
    m = _m("value", [((0,), float(np.float32(bad[0])), float(e[0]), 1.0), ((1,), float(np.float32(bad[1])), float(e[1]), 1.0)])
    assert T.known_bug("mlx", "expm1", c, m, "0.32.4").id == "mlx#4780"
    assert T.known_bug("mlx", "expm1", c, m, "0.32.5") is None
    assert T.known_bug("mlx", "expm1", c, _m("value", [((0,), float(e[0]) * 1.01, float(e[0]), 1.0)]), "0.32.4") is None
    assert T.known_bug("mlx", "expm1", c, _m("value", [((2,), 0.2, float(e[2]), 1e-8)]), "0.32.4") is None   # j == 0


def test_sig_torch_291_regressions():
    x = np.array([1.3968884559290018e-05, 0.5], np.float32)
    c = Case("expm1", "torch", "float32", {"x": x})
    g = float(np.float32(np.float32(math.exp(float(x[0]))) - np.float32(1)))
    m = _m("value", [((0,), g, math.expm1(float(x[0])), 1e-11)])
    assert T.known_bug("torch", "expm1", c, m, "2.9.1").id == "torch291-expm1"
    assert T.known_bug("torch", "expm1", c, m, "2.15.0") is None
    assert T.known_bug("torch", "expm1", c, _m("value", [((0,), 1.5e-5, 1.39e-5, 1e-11)]), "2.9.1") is None
    la = Case("logaddexp", "torch", "float32", {"x": np.array([1.216, 1.0], np.float32),
                                                "y": np.array([2.68e22, 2.0], np.float32)})
    assert T.known_bug("torch", "logaddexp", la, _m("special", [((0,), math.inf, 2.68e22)]), "2.9.1").id == \
        "torch291-logaddexp"
    assert T.known_bug("torch", "logaddexp", la, _m("special", [((1,), math.inf, 2.31)]), "2.9.1") is None
    # expm1: the MPS exp is up to 2 ulp off (measured), so f32(exp(x)) - 1 lands 2 ulp of 1 away
    xs = -1.2725812e-05
    e32 = np.float32(math.exp(xs))
    g2 = float(np.float32(np.nextafter(np.nextafter(e32, np.float32(0)), np.float32(0)) - np.float32(1)))
    c2 = Case("expm1", "torch", "float32", {"x": np.array([xs], np.float32)})
    assert T.known_bug("torch", "expm1", c2, _m("value", [((0,), g2, math.expm1(xs), 1e-11)]), "2.9.1").id == \
        "torch291-expm1"
    # logaddexp computed as log(exp(x) + exp(y)) in float32, exp results below 2^-126 flushed:
    # overflow below max(x, y) = 88.72, -inf when both terms flush, and the small term dropped
    lb = Case("logaddexp", "torch", "float32", {"x": np.array([88.0, -90.0, -84.394104, -84.394104], np.float32),
                                                "y": np.array([88.5, -87.5, -87.4, -84.0], np.float32)})
    ok = [((0,), math.inf, float(np.logaddexp(88.0, 88.5))), ((1,), -math.inf, float(np.logaddexp(-90.0, -87.5))),
          ((2,), float(np.float32(-84.394104)), float(np.logaddexp(-84.394104, -87.4)), 1e-4)]
    assert T.known_bug("torch", "logaddexp", lb, _m("value", ok[2:]), "2.9.1").id == "torch291-logaddexp"
    assert T.known_bug("torch", "logaddexp", lb, _m("special", ok[:2]), "2.9.1").id == "torch291-logaddexp"
    assert T.known_bug("torch", "logaddexp", lb, _m("value", ok[2:]), "2.15.0") is None
    # a value the naive formula does not give (both terms are normal at -84.39 / -84.0)
    assert T.known_bug("torch", "logaddexp", lb, _m("value", [((3,), -84.394104, float(np.logaddexp(-84.394104, -84.0)),
                                                                  1e-4)]), "2.9.1") is None
    hb = Case("logaddexp", "torch", "float16", {"x": np.array([-103.0], np.float16), "y": np.array([-103.0], np.float16)})
    assert T.known_bug("torch", "logaddexp", hb, _m("special", [((0,), -math.inf, -102.30685281944)]), "2.9.1").id == \
        "torch291-logaddexp"
    ab =Case("int_abs", "torch", "int32", {"x": np.array([190099047, -1008604267, 5], np.int32)})
    m2 = _m("exact", [((0,), 190099040, 190099047), ((1,), 1008604288, 1008604267)])
    assert T.known_bug("torch", "int_abs", ab, m2, "2.9.1").id == "torch291-int-abs"
    assert T.known_bug("torch", "int_abs", ab, _m("exact", [((2,), 4, 5)]), "2.9.1") is None


def test_pool_empty_positions():
    # last spatial dim of size 1, k=2, dil=2, pad=1: output 0 taps positions -1 and 1 (all padding)
    x = np.arange(4, dtype=np.float32).reshape(2, 2, 1, 1, 1)
    p = {"k": [1, 1, 2], "st": [1, 1, 1], "pad": [0, 0, 1], "dil": [1, 1, 2], "ceil": False}
    c = Case("max_pool3d", "torch", "float32", {"x": x}, params=p)
    assert T._pool_empty_positions(c) == [set(), set(), {0}]
    assert T._pool_empty_positions(Case("max_pool3d", "torch", "float32", {"x": x}, params=dict(p, dil=[1, 1, 1]))) \
        == [set(), set(), set()]


def test_pool_index_check_accepts_any_index_at_all_padding_windows():
    spec = registry()[("torch", "max_pool1d")]
    x = np.array([[[5.0]]], np.float32)
    p = {"k": [2], "st": [1], "pad": [1], "dil": [2], "ceil": False}
    c = Case("max_pool1d", "torch", "float32", {"x": x}, params=p)
    from airlean.fuzz.ops_torch_extra import pool_empty_sets
    assert pool_empty_sets([1], p) == [{0}]
    variants = [({"x": x.astype(np.float64)}, [np.array([[[-np.inf]]]), np.array([[[0]]])])]
    from airlean.fuzz.ops_torch_extra import _pool_index_check
    chk = _pool_index_check(1)
    assert chk([np.array([[[-np.inf]]]), np.array([[[0]]])], variants[0][0], variants[0][1], c) == []
    # an index past the input is still flagged
    assert chk([np.array([[[-np.inf]]]), np.array([[[1]]])], variants[0][0], variants[0][1], c)
    # a normal window with an index that does not point at the maximum is still flagged
    x = np.array([[[1.0, 5.0]]], np.float32)
    p3 = {"k": [2], "st": [1], "pad": [0], "dil": [1], "ceil": False}
    c3 = Case("max_pool1d", "torch", "float32", {"x": x}, params=p3)
    ms = chk([np.array([[[5.0]]]), np.array([[[0]]])], {"x": x.astype(np.float64)}, [np.array([[[5.0]]])], c3)
    assert ms and ms[0].kind == "index"
    del spec


def _ucase(op, d="uint32"):
    return Case(op, "torch", d, {"x": np.arange(6, dtype=np.dtype(d)).reshape(2, 3)}, params={"dim": 1, "kd": False})


def _crash(text):
    return Mismatch("crash", note="RuntimeError: " + text)


def test_sig_176296():
    for op, k in (("u_mul", "mul_dense_scalar_cast_uint_uint"), ("u_bitwise_xor", "bitwise_xor_strided_ulong_ulong"),
                  ("u_mul", "mul_strided_cast_uint")):
        assert T.known_bug("torch", op, _ucase(op), _crash("Failed to create function state object for: " + k),
                           "2.15.0").id == "pytorch#176296"
    # a reduction kernel name under a binary op is not labelled
    assert T.known_bug("torch", "u_mul", _ucase("u_mul"),
                       _crash("Failed to create function state object for: sum_reduction_uint_long"), "2.15.0") is None


def test_uint_sum_and_prod_cases_stay_below_int64_overflow():
    from airlean.fuzz.runner import make_case
    reg = registry()
    if ("torch", "u_prod") not in reg:
        pytest.skip("torch ops not registered")
    for op in ("u_sum", "u_prod"):
        for seed in range(40):
            c = make_case(reg[("torch", op)], seed, "torch")
            vals = [int(v) for v in np.asarray(c.logical("x")).reshape(-1)]
            if op == "u_sum":
                assert sum(vals) < 2 ** 63, (op, seed)
            else:
                assert math.prod(v for v in vals if v) < 2 ** 63, (op, seed)


# ----------------------------------------------------------------------------- 5. half-precision arbitration

@pytest.fixture
def half_runs(monkeypatch):
    """An exact design (cumsum of small integers in float16): the GPU drops one term; the CPU
    float16 path is wrong elsewhere; the CPU float32 path is exact."""
    spec = registry()[("mlx", "cumsum")]
    case = Case("cumsum", "mlx", "float16", {"x": np.array([1, 2, -1, 3, 2, 1], np.float16)},
                params={"axis": 0, "reverse": False, "inclusive": True}, exact_ref=True)

    def evaluate(spec_, c, dev="gpu", sentinel=True, variants=None):
        refs = compute_refs(spec_, c)
        out = np.asarray(refs[0][1][0], np.float32).copy()
        if c.dtype == "float16":
            out[2 if dev == "gpu" else 4] += 1
        ms = spec_.check([out], refs, c) + exact_outputs([out], refs[0][1], c.dtype)
        return EvalResult(ms, outputs=[out], refs=refs[0][1])
    monkeypatch.setattr(T, "evaluate", evaluate)
    monkeypatch.setattr(T, "run_repro_fresh", lambda path, timeout=900: "REPRODUCED")
    monkeypatch.setattr(T, "versions", lambda lib: {lib: "0.0.0"})
    monkeypatch.setattr(T.Triage, "_version", lambda self, lib: "0.0.0")
    return spec, case, evaluate


@pytest.mark.parametrize("half_acc", [True, False, None])
def test_half_precision_arbitration_needs_a_half_cpu_and_an_exact_design(tmp_path, half_runs, monkeypatch, half_acc):
    spec, case, evaluate = half_runs
    monkeypatch.setattr(T, "cpu_half_accumulates", lambda lib, op, d: half_acc)
    res = evaluate(spec, case)
    assert T.candidate(res.mismatches).kind == "exact"
    rec = T.Triage(str(tmp_path / str(half_acc)), log=lambda s: None).run(spec, case, res)
    if half_acc:
        assert rec["tier"] == "confirmed" and "half-precision arbitration" in rec["reason"], rec["reason"]
    else:
        assert rec["tier"] == "suspect" and "CPU backend shows" in rec["reason"]
    rec2 = T.Triage(str(tmp_path / "x"), log=lambda s: None).run(spec, replace(case, exact_ref=False), res)
    assert rec2["tier"] == "suspect"


def test_repro_params_keep_inf_and_nan(tmp_path):
    """Non-finite parameters anywhere in the params (a list, the last key, NaN) survive into the
    repro script."""
    from airlean.fuzz.repro import write_repro
    spec = registry()[("torch", "exp")]
    params = {"ord": float("inf"), "lim": [-float("inf"), 2.0], "fill": float("nan"), "tag": "inf,x"}
    c = Case("exp", "torch", "float32", {"x": np.ones(2, np.float32)}, params=params)
    rec = {"id": "t", "tier": "suspect", "category": "c", "message": "m", "samples": [], "kind_detail": "value"}
    src = open(write_repro(str(tmp_path / "r.py"), spec, c, rec)).read()
    head = src.split("\ndef run(")[0].replace("import torch\n", "").replace("import torch.nn.functional as F\n", "")
    ns = {}
    exec(head, ns)
    p = ns["p"]
    assert p["ord"] == math.inf and p["lim"] == [-math.inf, 2.0] and math.isnan(p["fill"]) and p["tag"] == "inf,x"


FAKE_WORKER = r'''
import json, os, sys, time
a = sys.argv
if "--replay" in a:                       # the GPU replay hangs again, the CPU replay is clean
    if a[a.index("--dev") + 1] == "gpu":
        time.sleep(60)
    print(json.dumps({"error": None, "candidate": None}))
    sys.exit(0)
out, tag = a[a.index("--out") + 1], a[a.index("--tag") + 1]
with open(os.path.join(out, f"current{tag}.json"), "w") as f:
    json.dump({"lib": "torch", "op": "index_reduce_", "seed": 5, "desc": "a case", "t": time.time(),
               "oracle": "boundary"}, f)
time.sleep(60)                            # a GPU command buffer that never completes
'''


def test_fuzz_worker_hang_is_killed_and_triaged_as_suspect(monkeypatch, tmp_path):
    """A case whose GPU work never completes blocked the whole campaign (torch 2.15
    index_reduce_ with NaN in self and source): the supervisor kills the worker after the case
    limit and records a SUSPECT hang."""
    from airlean.fuzz import driver
    (tmp_path / "fake.py").write_text(FAKE_WORKER)
    py = tmp_path / "py"
    py.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{tmp_path / "fake.py"}" "$@"\n')
    py.chmod(0o755)
    monkeypatch.setattr(driver, "CASE_LIMIT_S", {"eval": 1.0, "triage": 1.0})
    monkeypatch.setattr(driver, "POLL_S", 0.1)
    t0 = time.time()
    driver.run("torch", budget_minutes=0.1, out=str(tmp_path), tag="_t", python=str(py), oracle="boundary")
    assert time.time() - t0 < 45
    recs = [json.loads(line) for line in (tmp_path / "findings_t.jsonl").read_text().splitlines()]
    assert [(r["op"], r["tier"]) for r in recs] == [("index_reduce_", "suspect")]
    assert "hung" in recs[0]["reason"] and "hang" in recs[0]["category"]


def test_dead_worker_case_is_matched_against_the_known_bugs():
    """A dead worker has no output, so only signatures that list the kind ('hang' / 'crash') take
    part: mlx#4962 matches on the case alone but describes wrong values, never a hang."""
    p = {"stride": [1], "pad_lo": [0], "pad_hi": [2], "kdil": [1], "idil": [1], "groups": 4, "asym": True}
    c = Case("conv1d", "mlx", "float32", {"x": np.ones((2, 8, 4), np.float32), "w": np.ones((4, 3, 1), np.float32)},
             params=p)
    assert T.known_bug("mlx", "conv1d", c, None, "0.32.5").id == "mlx#4962"
    assert T.known_bug("mlx", "conv1d", c, Mismatch("hang"), "0.32.5") is None


DEAD_REPLAY = r'''
import json, sys
a = sys.argv
print(json.dumps({"known": "mlx#4962"} if "--known" in a else {"error": None, "candidate": None}))
'''


def test_hang_finding_carries_the_known_label(tmp_path):
    from airlean.fuzz import driver
    (tmp_path / "fake.py").write_text(DEAD_REPLAY)
    py = tmp_path / "py"
    py.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{tmp_path / "fake.py"}" "$@"\n')
    py.chmod(0o755)
    cur = {"lib": "mlx", "op": "conv1d", "seed": 1, "oracle": "metamorphic"}
    rec = driver.crash_triage(str(py), cur, str(tmp_path), "_t", hung=1800.0)
    assert rec["tier"] == "suspect" and rec["known"] == "mlx#4962"
    assert "known: mlx#4962" in rec["reason"]


def test_documented_tie_shared_by_the_cpu_is_not_confirmed(tmp_path, monkeypatch):
    """Rule (d) holds for soft kinds too: a tie broken against the documented first-occurrence
    rule is CONFIRMED only if the CPU backend breaks no tie."""
    spec = replace(_fake_spec("torch", "argmax"), tie_documented=True)
    case = Case("argmax", "torch", "float32", {"x": np.array([0, 3, 1, 3], np.float32)})
    tie = Mismatch("tie", n_bad=1, n_total=1, where=[], got=3, exp=1, note="tied value")
    state = {"cpu": [tie]}

    def gpu():
        return EvalResult([tie], outputs=[np.array(3)], refs=[np.array(1)])

    def evaluate(spec_, c, dev="gpu", sentinel=True, variants=None):
        # the CPU's own answer: index 1, the first occurrence
        return EvalResult(list(state["cpu"]), outputs=[np.array(1)]) if dev == "cpu" else gpu()
    monkeypatch.setattr(T, "evaluate", evaluate)
    monkeypatch.setattr(T, "run_repro_fresh", lambda path, timeout=900: "REPRODUCED")
    monkeypatch.setattr(T, "versions", lambda lib: {lib: "0.0.0"})
    monkeypatch.setattr(T.Triage, "_version", lambda self, lib: "0.0.0")
    rec = T.Triage(str(tmp_path / "a"), log=lambda s: None).run(spec, case, gpu())
    assert rec["tier"] != "confirmed" and "lean" not in rec.get("details", {}), rec["reason"]
    state["cpu"] = []
    rec = T.Triage(str(tmp_path / "b"), log=lambda s: None).run(spec, case, gpu())
    # triage made it CONFIRMED (so Lean was asked); fuzzcheck applies torch's documented
    # first-occurrence rule: index 3 holds the maximum, but index 1 is the first that does
    assert rec["details"]["lean"].startswith("verified: the GPU index 3 holds the extreme value"), rec["reason"]
    assert rec["tier"] == "confirmed"


def test_repro_samples_use_the_candidate_margin_for_every_kind():
    """The fresh-process repro must not reproduce a finding on a sub-margin value error: every
    finite sample tolerance is MARGIN times its bound, whatever the mismatch kind."""
    from airlean.fuzz.tolerance import MARGIN
    m = Mismatch("special", where=[0], got=np.nan, exp=1.0, bound=0.5,
                 sample=[((0,), np.nan, 1.0, 0.5), ((1,), 2.0, 1.0, 0.5)])
    assert [s[3] for s in T._samples(m)] == [0.5 * MARGIN, 0.5 * MARGIN]


def test_repro_exact_compare_flushes_like_the_triage(tmp_path):
    """An exact float32 / bfloat16 sample compares subnormals equal to zero in the repro, as
    cmp_exact does in the triage."""
    pytest.importorskip("torch")
    from airlean.fuzz.repro import write_repro
    spec = registry()[("torch", "exp")]
    for d, flushed in (("float32", True), ("bfloat16", True), ("float16", False)):
        c = Case("exp", "torch", d, {"x": np.ones(2, np.float32)})
        rec = {"id": "t", "tier": "suspect", "category": "c", "message": "m", "kind_detail": "exact",
               "samples": [[0, [0], 0.0, None]]}
        src = open(write_repro(str(tmp_path / f"{d}.py"), spec, c, rec)).read()
        ns = {"__name__": "repro"}
        exec(src, ns)
        tiny = 6e-8 if d == "float16" else 1e-40
        assert ns["bad_at"]([np.array([tiny])], 0, [0], 0.0, None) is (not flushed)
        assert ns["bad_at"]([np.array([1.0])], 0, [0], 0.0, None) is True


NO_CASE_WORKER = r'''
import time
time.sleep(60)                            # hangs before its first case (no current<tag>.json)
'''


def test_fuzz_worker_that_hangs_before_its_first_case_is_killed(monkeypatch, tmp_path):
    """The supervisor kills a worker that is still running past the budget plus the case limits,
    even when no case is current, and reports a tool failure."""
    from airlean.fuzz import driver
    (tmp_path / "fake.py").write_text(NO_CASE_WORKER)
    py = tmp_path / "py"
    py.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{tmp_path / "fake.py"}" "$@"\n')
    py.chmod(0o755)
    monkeypatch.setattr(driver, "CASE_LIMIT_S", {"eval": 1.0, "triage": 1.0})
    monkeypatch.setattr(driver, "POLL_S", 0.1)
    t0 = time.time()
    _, status = driver.run("torch", budget_minutes=0.1, out=str(tmp_path), tag="_t", python=str(py), oracle="boundary")
    assert time.time() - t0 < 50
    assert status.tool_failures and "before its first case" in status.tool_failures[0]


TOOL_FAILURE_WORKER = r'''
import json, os, sys, time
a = sys.argv
out, tag = a[a.index("--out") + 1], a[a.index("--tag") + 1]
open(os.path.join(out, "starts"), "a").write("start\n")
json.dump({"lib": "torch", "op": "add", "seed": 1, "t": time.time(), "phase": "triage"},
          open(os.path.join(out, f"current{tag}.json"), "w"))
sys.exit(4)                               # runner.main: a ToolError (e.g. no fuzzcheck)
'''


def test_fuzz_worker_tool_failure_stops_the_run(tmp_path):
    """A worker that exits with a tool failure (4) on a case is neither crash-triaged nor
    restarted: the run reports one tool failure (exit 4)."""
    from airlean.fuzz import driver
    (tmp_path / "fake.py").write_text(TOOL_FAILURE_WORKER)
    py = tmp_path / "py"
    py.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{tmp_path / "fake.py"}" "$@"\n')
    py.chmod(0o755)
    _, status = driver.run("torch", budget_minutes=0.1, out=str(tmp_path), tag="_t", python=str(py), oracle="boundary")
    assert status.tool_failures == [f"the fuzz worker stopped with a tool failure (log_t.txt in {tmp_path} says which)"]
    assert (tmp_path / "starts").read_text() == "start\n" and not (tmp_path / "findings_t.jsonl").exists()


def test_fuzz_worker_exits_4_on_a_tool_failure(monkeypatch, tmp_path):
    """runner.main: a ToolError of the loop (a Lean decider missing or failing) is logged and ends
    the worker with exit code 4 (errors.TOOL), which the supervisor reads as a tool failure."""
    import pytest

    from airlean.errors import TOOL, ToolError
    from airlean.fuzz import runner

    def fail(*a, **kw):
        raise ToolError("fuzz CONFIRMED needs `lake exe fuzzcheck`: no fuzzcheck")
    monkeypatch.setattr(runner, "run", fail)
    with pytest.raises(SystemExit) as e:
        runner.main(["--lib", "torch", "--out", str(tmp_path), "--tag", "_t"])
    assert e.value.code == TOOL
    assert "TOOL FAILURE: fuzz CONFIRMED needs" in (tmp_path / "log_t.txt").read_text()
