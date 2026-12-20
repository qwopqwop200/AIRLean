"""Lean decides fuzz CONFIRMED (airlean/fuzz/leanfuzz.py, lean/AIRLean/Fuzz).

* Known fuzz-found bugs (tests/fixtures/lean_fuzz/known.txt and the bug folders' lean_fuzz.txt /
  lean_fuzz.txt.gz, airlean/engine/bugdb.py: request lines captured from GPU runs of the bugs' cases; some
  have the documented wrong value planted, see the files' headers) must be confirmed by
  `lake exe airlean-bin fuzzcheck`.
* Near misses (the GPU value moved to within the bound, or to the exact answer) must not be.
* Differential, GPU-free: on generated cases with a correct output (the reference rounded to the
  dtype) Lean never confirms, and the extraction agrees with the fuzzer's float64 reference.
* Triage keeps a CONFIRMED only when Lean confirms an element; a fuzzcheck that is missing or
  fails stops the run (ToolError, exit 4), never a SUSPECT.
"""
from __future__ import annotations

import gzip
import math
import struct
from pathlib import Path

import numpy as np
import pytest
from conftest import lean_bin

from airlean.engine import bugdb
from airlean.fuzz import dtypes as D
from airlean.fuzz import leanfuzz as LF
from airlean.fuzz.core import compute_refs, logical_inputs
from airlean.fuzz.ops import registry
from airlean.fuzz.runner import make_case
from airlean.fuzz.tolerance import Mismatch
from airlean.lean import exe as leanexe

pytestmark = pytest.mark.lean
ROOT = Path(__file__).resolve().parents[2]
KNOWN = ROOT / "tests" / "fixtures" / "lean_fuzz" / "known.txt"
KNOWN_LARGE = KNOWN.with_name("known_public_large.txt.gz")     # long rows of public bugs
FOLDERS = bugdb.paths("lean_fuzz.txt") + bugdb.paths("lean_fuzz.txt.gz")
BUGS = {"N80", "N81", "O1",
        # lean/AIRLean/Fuzz/More.lean
        "N11", "N32", "N33", "N56",
        # section B bench cases: expm1, logaddexp, quantize, rms_norm / layer_norm, any, cumsum_vjp
        "mlx#4780", "torch291-expm1", "torch291-logaddexp", "mlx#4775", "mlx#4605", "mlx#4755",
        "mlx#4966-vjp"} | {p.parent.name for p in FOLDERS}


@pytest.fixture(scope="module")
def fuzzcheck():
    lean_bin("fuzzcheck")
    return LF.run


def _known():
    text = KNOWN.read_text() + "".join(
        gzip.decompress(p.read_bytes()).decode() if p.suffix == ".gz" else p.read_text()
        for p in [KNOWN_LARGE] + FOLDERS)
    return [ln for ln in text.splitlines() if ln and not ln.startswith("#")]


def _kv(line):
    return dict(t.split("=", 1) for t in line.split())


def _with(line, **kw):
    d = _kv(line)
    d.update(kw)
    return " ".join(f"{k}={v}" for k, v in d.items())


def _f(h):
    return struct.unpack(">d", bytes.fromhex(h))[0]


def test_known_bugs_confirmed(fuzzcheck):
    lines = _known()
    ans = fuzzcheck(lines)
    confirmed = {_kv(ln)["bug"] for ln, a in zip(lines, ans) if a["verdict"] == "confirmed"}
    assert confirmed == BUGS
    # no failing element of a known bug is within the bound
    assert not [ln[:80] for ln, a in zip(lines, ans) if a["verdict"] == "within"]


def _exact_answer(line, a):
    """The correct output of the element of a request line (as the request's `gpu` token)."""
    d = _kv(line)
    op = d["op"].split(".")[1]
    if op in ("argsort", "sort") and d.get("what") == "index":
        xs = [_f(h) + 0.0 for h in d["x"].split(",")]
        key = [(math.isnan(v), 0.0 if math.isnan(v) else v) for v in xs]     # NaN last
        return str(sorted(range(len(xs)), key=lambda i: key[i])[int(d["j"])])
    if op == "max_pool3d":
        return LF.hx(-np.inf)
    if op in ("argmax", "u_cumsum", "right_shift"):
        return d["ref"]
    if op.startswith("grad_max_pool") or d["dt"] in D.INTS or d["dt"] == "bool":
        return str(int(a["lo"]))
    return LF.hx(a["lo"])


def _near(line, gpu):
    """The request with the GPU value `gpu` (a complex output: the real part moved, the imaginary
    part the fuzzer's reference)."""
    d = _kv(line)
    if "gpu_im" in d:
        return _with(line, gpu=gpu, gpu_im=d["ref_im"])
    return _with(line, gpu=gpu)


def test_near_misses_not_confirmed(fuzzcheck):
    lines = _known()
    ans = fuzzcheck(lines)
    near, far = [], []
    for ln, a in zip(lines, ans):
        if a["verdict"] != "confirmed":
            continue
        near.append(_near(ln, _exact_answer(ln, a)))
        if a["bound"] > 0:          # a numeric model: within the bound on both sides
            lo, hi, b = a["lo"], a["hi"], a["bound"]
            near += [_near(ln, LF.hx(lo - 0.5 * b)), _near(ln, LF.hx(hi + 0.5 * b))]
            far.append(_near(ln, LF.hx(hi + 2 * b + 1e-30)))
    res = fuzzcheck(near)
    assert [r["verdict"] for r in res] == ["within"] * len(near), [r["why"] for r in res if r["verdict"] != "within"]
    assert all(r["verdict"] == "confirmed" for r in fuzzcheck(far))


def _addmm_line():
    """A request line of a generated mlx.addmm case (the GPU value is the rounded reference)."""
    spec = registry()[("mlx", "addmm")]
    c = next(c for c in (make_case(spec, s, "mlx") for s in range(40)) if c.dtype == "float32")
    refs = compute_refs(spec, c)[0][1]
    outs = [_rounded(r, c.dtype) for r in refs]
    return LF.requests(spec, c, outs, refs, Mismatch("value", where=[0] * outs[0].ndim, out=0))[0]


def test_fail_closed(fuzzcheck):
    ln = _addmm_line()
    assert fuzzcheck([ln])[0]["verdict"] == "within"
    a = _kv(ln)["a"].split(",")
    bad = [
        _with(ln, op="mlx.no_such_op"),                                  # no model
        _with(ln, a=",".join([LF.hx(np.nan)] + a[1:])),                  # NaN input
        _with(ln, ref=LF.hx(_f(_kv(ln)["ref"]) + 1.0)),                  # extraction disagrees
        _with(ln, a=",".join([LF.hx(3e38)] + a[1:])),                    # may overflow
        _with(ln, dt="float64"),                                         # no format
    ]
    assert [r["verdict"] for r in fuzzcheck(bad)] == ["unchecked"] * len(bad)


def test_decode_exact(fuzzcheck):
    """Binary64 bit patterns decode to the exact rationals (negation is exact, bound 0)."""
    rng = np.random.default_rng(0)
    xs = np.concatenate([rng.integers(0, 2**32, 300, dtype=np.uint64).astype(np.uint32).view(np.float32),
                         np.array([0.0, -0.0, 1e-45, -1e-45, 1.1754942e-38, 3.4028235e38], np.float32)])
    xs = xs[np.isfinite(xs)].astype(np.float64)
    lines = [f"op=mlx.negative dt=float32 gpu={LF.hx(-v)} x={LF.hx(v)}" for v in xs]
    ans = fuzzcheck(lines)
    assert [a["verdict"] for a in ans] == ["within"] * len(xs)
    assert [a["lo"] for a in ans] == list(-xs)


DIFF_OPS = [("mlx", "matmul"), ("mlx", "addmm"), ("mlx", "sum"), ("mlx", "mean"), ("mlx", "cumsum"),
            ("mlx", "conv1d"), ("mlx", "quantized_matmul"), ("mlx", "exp"), ("mlx", "log"),
            ("mlx", "sqrt"), ("mlx", "divide"), ("mlx", "max"), ("mlx", "argmax"), ("torch", "argmax"),
            ("torch", "argmin"), ("torch", "sort"),
            ("torch", "conv2d"), ("mlx", "gather_qmm"), ("mlx", "fp_quantized_matmul"),
            ("mlx", "block_masked_mm"), ("torch", "max_pool2d"), ("torch", "u_sum"),
            ("torch", "bitwise_and"), ("mlx", "logsumexp"), ("torch", "softmax"), ("mlx", "log_softmax"),
            # lean/AIRLean/Fuzz/More.lean
            ("mlx", "sdpa"), ("torch", "sdpa"), ("mlx", "remainder"), ("torch", "remainder"),
            ("torch", "scatter_reduce"), ("mlx", "scatter_reduce"), ("mlx", "m_scatter_set"),
            ("torch", "grad_hardtanh"), ("torch", "grad_relu6"), ("torch", "grad_max_pool2d"),
            ("torch", "group_norm"), ("mlx", "irfft_cdc"), ("mlx", "cu_sqrt"), ("torch", "c_sinh"),
            ("torch", "gammainc"), ("torch", "polygamma2"), ("torch", "grad_conv1d"),
            ("mlx", "expm1"), ("torch", "expm1"), ("mlx", "logaddexp"), ("torch", "logaddexp"),
            ("mlx", "any"), ("torch", "all"), ("mlx", "quantize"), ("mlx", "rms_norm_wview"),
            ("mlx", "layer_norm_wview"), ("mlx", "rms_norm"), ("mlx", "layer_norm"), ("mlx", "cumsum_vjp")]
DIFF_OUT = {"grad_max_pool2d": 1, "grad_conv1d": 1}       # the output checked (else 0)


def _rounded(r, d):
    r = np.asarray(r)
    if r.dtype == object:
        return D.int_wrap(r, d)
    if r.dtype.kind in "iub":
        return r
    if r.dtype.kind == "c":
        return D.round_to(r.real, d) + 1j * D.round_to(r.imag, d)
    return D.round_to(np.asarray(r, np.float64), d)


@pytest.mark.parametrize("lib,op", DIFF_OPS)
def test_correct_outputs_never_confirmed(fuzzcheck, lib, op):
    spec = registry()[(lib, op)]
    oi = DIFF_OUT.get(op, 0)
    lines, seeds = [], 0
    rng = np.random.default_rng(1)
    for seed in range(40):
        try:
            c = make_case(spec, seed, lib)
        except ModuleNotFoundError as e:
            pytest.skip(f"{e.name} not installed")
        if c.nelem() > 1 << 16:
            continue
        try:
            variants = compute_refs(spec, c)
        except ModuleNotFoundError as e:
            pytest.skip(f"{e.name} not installed")
        except Exception:  # noqa: BLE001  (a case the reference cannot compute)
            continue
        refs = variants[0][1]
        outs = [_rounded(r, c.dtype) for r in refs]
        if oi >= len(outs) or outs[oi].size == 0:
            continue
        o = outs[oi]
        w = [int(t) for t in np.unravel_index(int(rng.integers(o.size)), o.shape)]
        lines += LF.requests(spec, c, outs, refs, Mismatch("value", where=w, out=oi))
        seeds += 1
        if seeds >= 8:
            break
    assert lines, f"no request for {lib}.{op}"
    ans = fuzzcheck(lines)
    assert not [a["why"] for a in ans if a["verdict"] == "confirmed"]
    # the extraction agrees with the fuzzer's reference (else Lean says unchecked)
    assert not [a["why"] for a in ans if "reference" in a["why"]]
    assert any(a["verdict"] == "within" for a in ans)


def test_nan_inputs(fuzzcheck):
    """NaN inputs: IEEE 754 operations propagate NaN (and torch.maximum / minimum by their
    documentation); MLX documents no rule for maximum; sorting puts NaN last (MLX, NumPy) or, for
    PyTorch (undocumented), first or last."""
    nan, one = LF.hx(np.nan), LF.hx(1.0)
    lines = [f"op=mlx.add dt=float32 gpu={one} x={nan} y={one}",
             f"op=mlx.add dt=float32 gpu={nan} x={nan} y={one}",
             f"op=torch.maximum dt=float32 gpu={one} x={one} y={nan}",
             f"op=mlx.maximum dt=float32 gpu={one} x={one} y={nan}",
             f"op=mlx.add dt=float32 gpu={nan} x={nan} y={one} ref={one}"]
    assert [a["verdict"] for a in fuzzcheck(lines)] == ["confirmed", "within", "confirmed", "unchecked", "unchecked"]
    row = ",".join(LF.hx(v) for v in (2.0, np.nan, 1.0))
    sort = [f"op={lib}.argsort dt=float32 gpu={g} x={row} j=0 desc=0 stable=1 what=index"
            for lib in ("mlx", "torch") for g in (2, 1)]
    assert [a["verdict"] for a in fuzzcheck(sort)] == ["within", "confirmed", "within", "within"]
    vals = [f"op=mlx.sort dt=float32 gpu={g} x={row} j=2 desc=0 stable=1 what=value" for g in (nan, LF.hx(2.0))]
    assert [a["verdict"] for a in fuzzcheck(vals)] == ["within", "confirmed"]


def test_undocumented_inputs_unchecked(fuzzcheck):
    """Inputs the libraries document no rule for stay unchecked: NaN in any / all,
    a quantization step below MLX's scale floor, PyTorch's norms (no documented
    algorithm); expm1 and logaddexp propagate NaN (IEEE 754 / SpecialVal)."""
    nan, one, zero = LF.hx(np.nan), LF.hx(1.0), LF.hx(0.0)
    tiny = ",".join(LF.hx(1.0 + k * 2.0 ** -23) for k in range(32))
    lines = [f"op=mlx.any dt=float32 gpu=1 x={zero},{nan}", f"op=mlx.any dt=float32 gpu=0 x={zero},{one}",
             f"op=torch.logaddexp dt=float32 gpu={one} x={nan} y={one}",
             f"op=torch.logaddexp dt=float32 gpu={nan} x={nan} y={one}",
             f"op=mlx.quantize dt=float32 gpu={LF.hx(2.0)} x={tiny} j=0 bits=8",
             f"op=mlx.expm1 dt=float32 gpu={one} x={nan}", f"op=mlx.expm1 dt=float32 gpu={nan} x={nan}",
             f"op=torch.layer_norm dt=float32 gpu={LF.hx(9.0)} x={zero},{one} j=0 eps={LF.hx(1e-5)}"]
    assert [a["verdict"] for a in fuzzcheck(lines)] == ["unchecked", "confirmed", "confirmed", "within",
                                                        "unchecked", "confirmed", "within", "unchecked"]


def test_remainder_infinite_divisor(fuzzcheck):
    """torch.remainder is Python's modulus: a finite x over an infinite y is x when x is zero or
    has y's sign, else y (pytorch#200266: the GPU gives NaN). MLX documents no such rule."""
    nan, inf, ninf, m1, one = (LF.hx(v) for v in (np.nan, np.inf, -np.inf, -1.0, 1.0))

    def req(lib, x, y, gpu, ref=None, cpu=None):
        return f"op={lib}.remainder dt=bfloat16 gpu={gpu} x={x} y={y}" + (
            "" if ref is None else f" ref={ref}") + ("" if cpu is None else f" cpu={cpu}")
    lines = [req("torch", m1, inf, nan, ref=inf, cpu=inf), req("torch", one, inf, one),
             req("torch", one, ninf, ninf), req("torch", LF.hx(0.0), ninf, LF.hx(0.0)),
             req("torch", one, ninf, one), req("torch", m1, inf, nan, ref=nan),
             req("mlx", m1, inf, nan)]
    ans = fuzzcheck(lines)
    assert [a["verdict"] for a in ans] == ["confirmed", "within", "within", "within", "confirmed",
                                           "unchecked", "unchecked"], [a["why"] for a in ans]
    assert ans[0]["cpu"] == "within"


def test_conv_weight_gradient_batch_2_16(fuzzcheck):
    """pytorch PR #193577: dw and db of a convolution with batch >= 2^16 (the bench case
    B-torch193577, generated GPU-free) with the batches past 2^16 left out, as the GPU does (its
    value 36805.855 at dw[0, 0, 1] in the bench run is within 3 of that), are confirmed; the
    correctly rounded values are within."""
    pytest.importorskip("torch")
    spec = registry()[("torch", "grad_conv1d")]
    c = make_case(spec, 2746507024190917160, "torch")
    refs = compute_refs(spec, c)[0][1]
    ok = [_rounded(r, "float32") for r in refs]
    x = logical_inputs(c)
    X, G = x["x"][:1 << 16], x["g"][:1 << 16]
    bad = [ok[0], _rounded(np.einsum("no,nk->ok", G[:, :, 0], X[:, 0, :])[:, None, :], "float32"),
           _rounded(G[:, :, 0].sum(0), "float32")]
    for out, w in ((1, [0, 0, 1]), (2, [0])):
        lines = LF.requests(spec, c, bad, refs, Mismatch("value", where=w, out=out), cpu=ok)
        good = LF.requests(spec, c, ok, refs, Mismatch("value", where=w, out=out))
        ans = fuzzcheck(lines + good)
        assert [(a["verdict"], a.get("cpu")) for a in ans] == [("confirmed", "within"), ("within", None)], \
            [a["why"] for a in ans]


def test_documented_first_occurrence(fuzzcheck):
    """torch.argmax / argmin document the first index of the extreme value: a GPU index that holds
    it but is not the first is confirmed, when the fuzzer's reference is that first index. MLX
    documents no tie rule; a tie of zeros (whose signs the check does not see) and a request
    without the reference stay within."""
    def req(op, xs, gpu, ref):
        return f"op={op} dt=float32 odt=int64 x={LF.vals(np.array(xs), 'float32')} gpu={gpu}" + (
            "" if ref is None else f" ref={ref}")
    up, down, zeros = (1.0, 3.0, 3.0, 0.0), (2.0, -1.0, 5.0, -1.0), (-1.0, 0.0, 0.0)
    lines = [req("torch.argmax", up, 2, 1), req("torch.argmax", up, 1, 1), req("mlx.argmax", up, 2, 1),
             req("torch.argmin", down, 3, 1), req("torch.argmax", zeros, 2, 1),
             req("torch.argmax", up, 2, None), req("torch.argmax", up, 2, 2)]
    ans = fuzzcheck(lines)
    assert [a["verdict"] for a in ans] == ["confirmed", "within", "within", "confirmed", "within",
                                           "within", "unchecked"], [a["why"] for a in ans]
    assert "first" in ans[0]["why"] and "first" in ans[-1]["why"]


def _triage_case():
    """A Triage without a run, the matmul spec and case, and run(delta, op, cpu_delta): its _lean
    on a record whose output element [1, 2] is off by delta on the GPU and cpu_delta on the CPU;
    (the [GPU, CPU] verdict pairs, the record)."""
    from airlean.fuzz.core import Case
    from airlean.fuzz.triage import Triage

    spec = registry()[("mlx", "matmul")]
    rng = np.random.default_rng(0)
    c = Case("matmul", "mlx", "float32", {"a": rng.standard_normal((4, 8)).astype(np.float32),
                                          "b": rng.standard_normal((8, 3)).astype(np.float32)})
    refs = compute_refs(spec, c)[0][1]
    logs = []
    t = Triage.__new__(Triage)
    t.log = logs.append

    class Res:
        pass

    def run(delta, op=None, cpu_delta=0.0):
        res, rc = Res(), Res()
        res.outputs, res.refs = [D.round_to(np.asarray(refs[0], np.float64), "float32").copy()], refs
        rc.outputs = [res.outputs[0].copy()]
        res.outputs[0][1, 2] += delta
        rc.outputs[0][1, 2] += cpu_delta
        rec = {"id": "f", "reason": "r", "details": {}}
        s = spec if op is None else registry()[("mlx", op)]
        case = c if op is None else Case(op, "mlx", "float32", c.inputs)
        pairs = t._lean(s, case, res, Mismatch("value", where=[1, 2], out=0), rec, case, rc, None)
        return pairs, rec
    return run, logs


def test_triage_hook(fuzzcheck):
    """The gate's `lean element`: an element Lean confirms on the GPU and finds within on the CPU."""
    run, logs = _triage_case()
    pairs, rec = run(1.0)
    assert ["confirmed", "within"] in pairs and rec["details"]["lean"].startswith("verified")
    pairs, rec = run(1.0, cpu_delta=1.0)        # the CPU is as wrong: our model may be
    assert pairs and ["confirmed", "within"] not in pairs and {p[1] for p in pairs} == {"confirmed"}
    assert rec["details"]["lean"].startswith("unchecked: the CPU backend's value is not within")
    pairs, rec = run(1e-7)
    assert ["confirmed", "within"] not in pairs and rec["details"]["lean"].startswith("refuted") and logs
    pairs, rec = run(1.0, op="hadamard_transform")
    assert not pairs and rec["details"]["lean"].startswith("unchecked")


GATE = {"kind": "value", "dtype": "float32", "tie_documented": False, "reps": 3, "cpu": "pass",
        "cpu32": None, "exact_ref": False, "half_acc": None, "fresh": "REPRODUCED",
        "lean": [["within", "within"], ["confirmed", "within"]]}


@pytest.mark.parametrize("change, missing", [
    ({}, []),
    ({"kind": "semantics"}, ["hard kind"]),
    ({"kind": "tie"}, ["hard kind"]),
    ({"kind": "tie", "tie_documented": True}, []),
    ({"reps": 2}, ["3/3"]),
    ({"reps": 3.5}, ["3/3"]),
    ({"cpu": "value"}, ["cpu"]),
    ({"cpu": "error"}, ["cpu"]),
    # a half-precision special value that the CPU's float32 path shows too
    ({"kind": "special", "dtype": "float16", "cpu32": "special"}, ["cpu"]),
    ({"kind": "special", "dtype": "float32", "cpu32": "special"}, []),
    # half-precision arbitration: an exact design, a CPU that accumulates in half, float32 passes
    ({"kind": "exact", "dtype": "bfloat16", "cpu": "exact", "exact_ref": True, "half_acc": True, "cpu32": "pass"}, []),
    ({"kind": "exact", "dtype": "bfloat16", "cpu": "exact", "exact_ref": True, "half_acc": None, "cpu32": "pass"}, ["cpu"]),
    ({"kind": "exact", "dtype": "bfloat16", "cpu": "exact", "exact_ref": False, "half_acc": True, "cpu32": "pass"}, ["cpu"]),
    ({"kind": "exact", "dtype": "bfloat16", "cpu": "error", "exact_ref": True, "half_acc": True, "cpu32": "pass"}, ["cpu"]),
    ({"kind": "exact", "dtype": "float32", "cpu": "exact", "exact_ref": True, "half_acc": True, "cpu32": "pass"}, ["cpu"]),
    ({"fresh": "NOT REPRODUCED"}, ["fresh"]),
    ({"lean": [["confirmed", "confirmed"], ["confirmed", "unchecked"]]}, ["lean element"]),
    ({"lean": []}, ["lean element"]),
])
def test_fuzz_gate(change, missing):
    """verdictcheck's fuzz path (lean/AIRLean/Verdict/FuzzGate.lean): the conditions that fail."""
    from airlean.fuzz.triage import Triage
    lean_bin("verdictcheck")
    assert Triage._gate(None, dict(GATE, **change)) == missing


def test_triage_lean_failure_is_a_tool_failure(fuzzcheck, monkeypatch, tmp_path):
    """fuzzcheck that crashes, answers what it cannot mean, or is not built: ToolError (exit 4)."""
    from airlean.errors import ToolError
    run, _ = _triage_case()

    def crash(*a, **kw):
        raise leanexe.LeanError("exit 3: boom")
    monkeypatch.setattr(leanexe, "run", crash)
    with pytest.raises(ToolError, match="fuzzcheck failed .LeanError: exit 3: boom"):
        run(1.0)
    for bad in ("x maybe why=?", "x confirmed cpu=maybe why=?"):
        monkeypatch.setattr(leanexe, "run", lambda exe, lines, bad=bad, **kw: [bad] * len(lines))
        with pytest.raises(ToolError, match="fuzzcheck failed"):
            run(1.0)
    monkeypatch.setattr(leanexe, "BIN", tmp_path / "missing")
    with pytest.raises(ToolError, match="fuzz CONFIRMED needs `lake exe fuzzcheck`: no fuzzcheck"):
        run(1.0)


def test_fuzzcheck_soundness_regressions(fuzzcheck):
    """Regression tests for LBUG011–LBUG019 (zero false positives on FTZ, underflow, overflow,
    addmm alpha=0, destination-rounded cast refs, and negative integer shifts)."""
    hx = LF.hx
    sub32 = 2.0 ** -127
    z, one, nan, inf = hx(0.0), hx(1.0), hx(np.nan), hx(np.inf)

    # LBUG011: complex reductions under FTZ & c_prod intermediate underflow
    sub16 = ",".join([hx(sub32)] * 16)
    z16 = ",".join([z] * 16)
    a16 = ",".join([hx(2.0 ** -100)] * 16)
    c16 = ",".join([hx(2.0 ** -27)] * 16)
    p100, m100 = hx(2.0 ** 100), hx(2.0 ** -100)
    r16 = hx(16 * sub32)
    c_lines = [
        f"op=mlx.c_sum dt=float32 part=0 re={sub16} im={z16} ref={r16} gpu={z}",
        f"op=mlx.c_sum dt=float32 part=0 re={sub16} im={z16} ref={r16} gpu={one}",
        f"op=mlx.c_matmul dt=float32 part=0 re={a16} im={z16} re2={c16} im2={z16} ref={r16} gpu={z}",
        f"op=mlx.c_matmul dt=float32 part=0 re={a16} im={z16} re2={c16} im2={z16} ref={r16} gpu={one}",
        f"op=torch.c_sum dt=float32 a={sub16} b={z16} ref={r16} ref_im={z} gpu={z} gpu_im={z}",
        f"op=torch.c_mean dt=float32 a={sub16} b={z16} ref={hx(sub32)} ref_im={z} gpu={z} gpu_im={z}",
        f"op=torch.c_sum dt=float32 a={sub16} b={z16} ref={r16} ref_im={z} gpu={one} gpu_im={z}",
        f"op=torch.c_matmul dt=float32 a={a16} b={z16} c={c16} e={z16} ref={r16} ref_im={z} gpu={z} gpu_im={z}",
        f"op=torch.c_prod dt=float32 a={m100},{m100},{p100} b={z},{z},{z} gpu={z} gpu_im={z}",
        f"op=torch.c_prod dt=float32 a={hx(2.0)},{hx(3.0)} b={z},{z} gpu={hx(6.0)} gpu_im={z}",
        f"op=torch.c_prod dt=float32 a={hx(2.0)},{hx(3.0)} b={z},{z} gpu={hx(9.0)} gpu_im={z}",
    ]
    assert [a["verdict"] for a in fuzzcheck(c_lines)] == [
        "within", "confirmed", "within", "confirmed",
        "within", "within", "confirmed", "within",
        "unchecked", "within", "confirmed",
    ]

    # LBUG012: scatter_reduce prod intermediate overflow/underflow vs intentional +-2 overflow
    twos = ",".join([hx(2.0)] * 130)
    idx130 = ",".join(["0"] * 130)
    sr_base = "op=torch.scatter_reduce dt=float32"
    sr_lines = [
        f"{sr_base} self={p100} t=0 n=1 i=0,0 v={p100},{z} red=prod inc=1 gpu={nan}",
        f"{sr_base} self={m100} t=0 n=1 i=0,0 v={m100},{p100} red=prod inc=1 gpu={z}",
        f"{sr_base} self={p100} t=0 n=1 i=0,0 v={p100},{m100} red=prod inc=1 gpu={inf}",
        f"{sr_base} self={hx(2.0)} t=0 n=1 i={idx130} v={twos} red=prod inc=1 gpu={inf}",
        f"{sr_base} self={hx(2.0)} t=0 n=1 i={idx130} v={twos} red=prod inc=1 gpu={z}",
    ]
    assert [a["verdict"] for a in fuzzcheck(sr_lines)] == ["unchecked", "unchecked", "unchecked", "within", "confirmed"]

    # LBUG013: sdpa FTZ subnormals (normal path and fully masked o0 path)
    sdpa_ref = hx(math.exp(1.0) / (math.exp(1.0) + math.exp(-1.0)))
    o0_ftz = hx(math.exp(1.0) / (math.exp(1.0) + 1.0))
    p127, n127 = hx(2.0 ** 127), hx(-(2.0 ** 127))
    s32, f5 = hx(sub32), hx(5.0)
    sdpa_lines = [
        f"op=mlx.sdpa dt=float32 q={s32} k={p127},{n127} v={one},{z} scale={one} ref={sdpa_ref} gpu={hx(0.5)}",
        f"op=mlx.sdpa dt=float32 q={s32} k={p127},{n127} v={one},{z} scale={one} ref={sdpa_ref} gpu={z}",
        f"op=mlx.sdpa dt=float32 q={s32},{one} k={p127},{one},{n127},{z} v={one},{z} scale={one} keep=0,0 gpu={o0_ftz}",
        f"op=mlx.sdpa dt=float32 q={s32},{one} k={p127},{one},{n127},{z} v={one},{z} scale={one} keep=0,0 gpu={f5}",
    ]
    assert [a["verdict"] for a in fuzzcheck(sdpa_lines)] == ["within", "confirmed", "within", "confirmed"]

    # LBUG014: var/std FTZ squared deviation underflow with ddof > 0
    d = 3.0 * (2.0 ** -65)
    vx = ",".join(hx(v) for v in (d, -d, d, -d))
    var_lines = [
        f"op=torch.var dt=float32 ddof=3 x={vx} gpu={z}",
        f"op=torch.std dt=float32 ddof=3 x={vx} gpu={z}",
        f"op=torch.var dt=float32 ddof=3 x={vx} gpu={one}",
        f"op=torch.std dt=float32 ddof=3 x={vx} gpu={one}",
    ]
    assert [a["verdict"] for a in fuzzcheck(var_lines)] == ["within", "within", "confirmed", "confirmed"]

    # LBUG015: mlx.median even-length intermediate sum overflow
    med_lines = [
        f"op=mlx.median dt=float32 x={hx(2.0 ** 127)},{hx(2.0 ** 127 + 2.0 ** 104)} gpu={inf}",
        f"op=mlx.median dt=float32 x={hx(2.0 ** 127)},{hx(2.0 ** 127)} gpu={inf}",
        f"op=mlx.median dt=float32 x={one},{hx(3.0)} gpu={hx(2.0)}",
        f"op=mlx.median dt=float32 x={one},{hx(3.0)} gpu={hx(5.0)}",
    ]
    assert [a["verdict"] for a in fuzzcheck(med_lines)] == ["unchecked", "unchecked", "within", "confirmed"]

    # LBUG016: addmm NaN in a/b with alpha=0, subnormal FTZ, non-finite, or absent
    addmm_base = f"op=torch.addmm dt=float32 a={nan},{one} b={one},{one} beta={one} c={hx(2.0)} gpu={hx(2.0)}"
    addmm_lines = [
        f"{addmm_base} alpha={z}",
        f"{addmm_base} alpha={hx(sub32)}",
        f"{addmm_base} alpha={inf}",
        addmm_base,
        f"{addmm_base} alpha={one}",
    ]
    assert [a["verdict"] for a in fuzzcheck(addmm_lines)] == [
        "unchecked", "unchecked", "unchecked", "unchecked", "confirmed",
    ]

    # LBUG017: avg_pool float16 gradual underflow (fl not divided by denom)
    apx = ",".join([hx(7.0 * (2.0 ** -24))] * 16)
    ap_lines = [
        f"op=torch.avg_pool2d dt=float16 denom={hx(16.0)} x={apx} gpu={z}",
        f"op=torch.avg_pool2d dt=float16 denom={hx(16.0)} x={apx} gpu={one}",
    ]
    assert [a["verdict"] for a in fuzzcheck(ap_lines)] == ["within", "confirmed"]

    # LBUG018: astype & fp_dequantize accept destination-rounded float16 reference (0.5 ulp)
    cast_lines = [
        f"op=mlx.astype dt=int32 odt=float16 x=2049 ref={hx(2048.0)} gpu={hx(2048.0)}",
        f"op=mlx.astype dt=int32 odt=float16 x=2049 ref={hx(2048.0)} gpu={hx(2060.0)}",
        f"op=mlx.astype dt=float32 odt=float16 x={hx(2049.0)} ref={hx(2048.0)} gpu={hx(2048.0)}",
        f"op=mlx.astype dt=float32 odt=float16 x={hx(2049.0)} ref={hx(2048.0)} gpu={hx(2060.0)}",
        f"op=mlx.fp_dequantize dt=float16 x={hx(2049.0)} ref={hx(2048.0)} gpu={hx(2048.0)}",
        f"op=mlx.fp_dequantize dt=float16 x={hx(2049.0)} ref={hx(2048.0)} gpu={hx(2060.0)}",
    ]
    assert [a["verdict"] for a in fuzzcheck(cast_lines)] == [
        "within", "confirmed", "within", "confirmed", "within", "confirmed",
    ]

    # LBUG019: negative shifts in Check.intRef are unchecked (not confirmed)
    shift_lines = [
        "op=mlx.left_shift dt=int32 odt=int32 x=5 y=-1 gpu=0",
        "op=mlx.right_shift dt=int32 odt=int32 x=5 y=-1 gpu=0",
        "op=mlx.left_shift dt=int32 odt=int32 x=5 y=2 gpu=20",
        "op=mlx.left_shift dt=int32 odt=int32 x=5 y=2 gpu=21",
    ]
    assert [a["verdict"] for a in fuzzcheck(shift_lines)] == ["unchecked", "unchecked", "within", "confirmed"]
