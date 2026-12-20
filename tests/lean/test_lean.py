"""The Lean side, checked from Python (docs/lean.md).

Access sets against the Lean definitions: regression fixtures run under
tests/leancheck.py, which logs every access Machine.rec records and
has `lake exe airlean-test accesscheck` (lean/Cmd/AccessCheck.lean) check the table against `AccessSets.Safe` per
barrier interval and `AccessSets.CrossOK` across threadgroups, definitions proved equal to their
Boolean checks. Every race the interpreter reports (except the benign ones) must violate them,
and every violation must be a pair the interpreter compared (Machine._conflict).

Error bounds (lean/AIRLean/Bounds/ErrorBounds.lean): the fuzzer's bound
functions are evaluated on inputs whose proved worst-case error is known exactly (Fractions), for
every reduction length and dtype the generators use; the code's bound must cover it. Their
formulas come from lean/AIRLean/Bounds/Fuzz.lean through airlean/fuzz/bounds_gen.py:
the committed file must be what `lake exe airlean-test boundsgen` prints, and its interval evaluation
must hold the exact value `lake exe airlean-test boundsgen eval` computes.

Orderings (lean/AIRLean/Hazard/CmdOrder.lean): the traces of the gaps the first model found go through
`lake exe airlean-bin hazardcheck`'s pairing (hazard.lean.pairs), which finds each ordering (the right answer
is no pair).
"""
from __future__ import annotations

import json
import subprocess
from fractions import Fraction as F
from pathlib import Path

import pytest
from conftest import lean_bin

LEAN = Path(__file__).resolve().parents[2] / "lean"


@pytest.fixture(scope="module")
def accesscheck() -> Path:
    return lean_bin("accesscheck") / "accesscheck"


def _table(path, rows):
    path.write_text("".join(" ".join(map(str, r)) + "\n" for r in rows))
    return path

@pytest.mark.lean
@pytest.mark.parametrize("fid,launch,races", [
    ("mlx4807_sort_partition", "buggy", True),       # race between threadgroups
    ("mlx4807_sort_partition", "fixed", False),
    ("torch207900_int8pack_race", "buggy", True),    # race inside a threadgroup
    ("torch207900_int8pack_race", "fixed", False),   # only same-value SUSPECTs: LastSame
])
def test_access_sets_against_lean(accesscheck, fid, launch, races, monkeypatch):
    """leancheck on regression fixtures: no disagreement, and the Lean check flags words
    exactly in the launches with a race, which the interpreter reports (leancheck logs the
    interpreter's accesses: stage B runs there)."""
    import golden_cases as gc
    import leancheck
    from sem_ref import run_dispatch_ll
    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", run_dispatch_ll)   # the interpreter's
    case = next(c for c in gc.MANIFEST if c["id"] == fid)
    res, v = leancheck.checked(lambda: gc._regress_launch(case, launch))
    assert v["bytes"] > 0 and not v.get("error") and not v["partial"], v
    assert v["count"] == 0, v["disagree"]
    reported = any(f["kind"] == "race" for f in res["findings"])    # any tier: Lean's replay decides it
    assert bool(v["flagged"]) == races and (reported or not races)


@pytest.mark.lean
def test_lean_check_disagreements(accesscheck, tmp_path):
    """Both directions of leancheck._Log.check on hand-made tables. Thread 0 writes bytes 0-1
    and thread 1 reads bytes 2-3 of word 0 (no shared byte): a race claimed there is wrong.
    Thread 0 writes and thread 1 reads byte 4 (word 1): a pair the interpreter must compare."""
    from types import SimpleNamespace as NS

    from leancheck import _Log
    a = NS(name="buf", sbase=0)
    rows = [[0, 0, 3, 7, 0, 2, "w", "0102", 0], [0, 0, 3, 7, 2, 2, "r", "-", 1],
            [0, 0, 3, 7, 4, 1, "w", "05", 0], [0, 0, 3, 7, 4, 1, "r", "-", 1]]
    path = _table(tmp_path / "t", rows)
    log = _Log(None)
    log.bytes, log.tgs = 6, {0}
    log.names[7] = ("buf", 0)
    log.claim(("u", 0, 0, 7, 0), "definite", 12, a, 0)
    v = log.check(path)
    assert v["flagged"] == 1 and v["count"] == 2, v
    assert "line 12 on buf offset 0" in v["disagree"][1] and "AccessSets.Safe accepts" in v["disagree"][1]
    assert "Safe fails on buf offset 4" in v["disagree"][0]
    log.claims, log.compared = {}, {("u", 0, 0, 7, 1)}
    assert log.check(path)["count"] == 0
    log.compared, log.capped = set(), {(7, 1)}      # a full record list excuses the miss
    assert log.check(path)["count"] == 0


def _trace(tmp_path, evs):
    from airlean import hazard
    p = tmp_path / "t.events.jsonl"
    p.write_text("".join(json.dumps(dict(e, pid=1, n=i)) + "\n" for i, e in enumerate(evs)))
    (t,) = hazard.load_traces(p).values()
    return t


_BUF = {"ev": "buffer", "uid": 9, "hazard": "untracked"}


def _cb(cb, q, enc, *after):
    return [{"ev": "cb", "cb": cb, "q": q}, *after, {"ev": "enc", "enc": enc, "cb": cb, "kind": "compute"}]


def _op(cb, enc):
    return {"ev": "dispatch", "enc": enc, "cb": cb, "bufs": [["x", 9]]}


_WAIT = {"ev": "wait", "cb": 3, "event": 7, "value": 1}
MISSED = {
    # reverse event: b is encoded first and waits for the event a's CB signals
    "reverse-event": [_BUF, *_cb(3, 2, 30, _WAIT), _op(3, 30), {"ev": "commit", "cb": 3},
                      *_cb(1, 1, 10), _op(1, 10), {"ev": "signal", "cb": 1, "event": 7, "value": 1},
                      {"ev": "commit", "cb": 1}],
    # host then event: host waits for a's CB, then commits a CB that signals
    "host-then-event": [_BUF, *_cb(1, 1, 10), _op(1, 10), *_cb(3, 2, 30, _WAIT), _op(3, 30),
                        {"ev": "commit", "cb": 3}, {"ev": "commit", "cb": 1},
                        {"ev": "host_wait", "cb": 1, "status": 4}, *_cb(2, 1, 20),
                        {"ev": "signal", "cb": 2, "event": 7, "value": 1}, {"ev": "commit", "cb": 2}],
    # host_signal events (setSignaledValue:) signal their event
    "host-signal": [_BUF, *_cb(1, 1, 10), _op(1, 10), *_cb(3, 2, 30, _WAIT), _op(3, 30),
                    {"ev": "commit", "cb": 3}, {"ev": "commit", "cb": 1},
                    {"ev": "host_wait", "cb": 1, "status": 4},
                    {"ev": "host_signal", "event": 7, "value": 1}],
    # the later-encoded CB was committed and waited for before the earlier one was committed
    "reverse-host": [_BUF, *_cb(1, 1, 10), _op(1, 10), *_cb(2, 1, 20), _op(2, 20),
                     {"ev": "commit", "cb": 2}, {"ev": "host_wait", "cb": 2, "status": 4},
                     {"ev": "commit", "cb": 1}],
}


@pytest.mark.lean
@pytest.mark.parametrize("name", sorted(MISSED))
def test_hazard_orderings_cmdorder_misses(tmp_path, name):
    from bindings_ref import pairs
    assert pairs(_trace(tmp_path, MISSED[name]), lambda op, u: True, {}, {}, []) == []


# Random small traces (several queues and an unknown one, serial / concurrent / blit encoders,
# barriers, MTLFences, events, tracked and untracked buffers, MLX fence kernels, commits out of
# encoding order, host waits / completions / event reads and sets), for tests/lean/test_lean_hazard.py
# and tests/lean/test_lean_rec_read.py.
def _random_events(rng):
    """Events of one random trace, MLX fence kernels {seq: (kernel, uid, value)}."""
    bufs = [{"ev": "buffer", "uid": u, "hazard": h} for u, h in
            ((1, "untracked"), (2, "tracked"), (3, "untracked"), (4, "untracked"))]
    seqs, fences, enc_id = iter(range(100)), {}, iter(range(10, 100))
    per_cb, after = [], []
    for cb in range(1, rng.randint(2, 4) + 1):
        evs = [{"ev": "cb", "cb": cb, "q": rng.choice([100, 100, 200, 200, 0])}]
        if rng.random() < 0.2:
            evs.append({"ev": "enqueue", "cb": cb})
        for _ in range(rng.randint(1, 2)):
            if rng.random() < 0.3:
                evs.append({"ev": rng.choice(["signal", "wait"]), "cb": cb,
                            "event": rng.choice([7, 8]), "value": rng.randint(1, 3)})
            e, kind = next(enc_id), rng.choice(["compute", "compute", "blit"])
            evs.append({"ev": "enc", "enc": e, "cb": cb, "kind": kind, "concurrent": rng.random() < 0.4})
            if rng.random() < 0.25:
                evs.append({"ev": "fence_wait", "enc": e, "cb": cb, "fence": rng.choice([55, 56])})
            for i in range(rng.randint(1, 2)):
                if i and rng.random() < 0.4:
                    evs.append({"ev": "barrier", "enc": e, "scope": rng.choice([1, 2]),
                                **({"resources": [["x", rng.randint(1, 3)]]} if rng.random() < 0.5 else {})})
                seq = next(seqs)
                if kind == "compute" and rng.random() < 0.2:
                    fences[seq] = (rng.choice(["fence_update", "fence_wait"]), rng.choice([4, 4, 4, None]),
                                   rng.choice([1, 2, 3, None]))
                    us = [4]
                else:
                    us = rng.sample([1, 2, 3], rng.randint(1, 2))
                evs.append({"ev": "dispatch" if kind == "compute" else "blit", "enc": e, "cb": cb,
                            "seq": seq, "bufs": [["x", u] for u in us], "dst": ["x", us[0]], "size": 4})
            if rng.random() < 0.25:
                evs.append({"ev": "fence_update", "enc": e, "cb": cb, "fence": rng.choice([55, 56])})
            evs.append({"ev": "end", "enc": e, "cb": cb})
        if rng.random() < 0.3:
            evs.append({"ev": "signal", "cb": cb, "event": rng.choice([7, 8]), "value": rng.randint(1, 3)})
        if rng.random() < 0.9:
            evs.append({"ev": "commit", "cb": cb})
            after += [{"ev": k, "cb": cb, "status": 4} for k in ("host_wait", "complete")
                      if rng.random() < 0.35]
        per_cb.append(evs)
    out = list(bufs)
    while any(per_cb):
        evs = rng.choice([x for x in per_cb if x])
        out.append(evs.pop(0))
        if out[-1]["ev"] == "commit":     # its host waits and completions come later
            for e in after:
                if e["cb"] == out[-1]["cb"]:
                    per_cb.append([e])
        if rng.random() < 0.08:
            out.append({"ev": rng.choice(["host_event", "host_signal"]),
                        "event": rng.choice([7, 8]), "value": rng.randint(1, 3)})
    return out, fences


# ---------------------------------------------------------------- error bounds (ErrorBounds.lean)
# Two accumulator cases (the fuzzer's u is the input dtype's): the accumulator is the output type
# (no final rounding), or it has at least one more bit (u_acc <= u / 2) and the result is rounded
# once to the output type (`round_out`). The proved bounds grow with u_acc, so u / 2 is the worst.

def _fuzz_case(op, d, inputs, **params):
    from airlean.fuzz.core import Case
    return Case(op, "torch", d, inputs, params=params)


def _pm_ones(n):
    """+1, -1, ... (and a final 0 when n is odd): mean 0, sum|x| = 2 floor(n / 2)."""
    import numpy as np
    x = np.where(np.arange(n) % 2 == 0, 1.0, -1.0)
    if n % 2:
        x[-1] = 0.0
    return x


def _worst(err, u, A):
    """max over the two accumulator cases; err(ua) is the bound before the final rounding."""
    return max(err(u), err(u / 2) + u * (A + err(u / 2)))


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_sum_mean_bounds_cover_lean(d):
    """`sum_python` and `mean_bound`: ops_reduce.sum_bound covers the proved error for every n
    (sum: (n - 1) u sum|x|; mean: (n u + (n - 1) u^2) sum|x| / n), with no condition on n u."""
    import numpy as np

    from airlean.fuzz import gen as G
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_reduce import sum_bound
    u = F(acc_u(d))
    for n in sorted(set(G.REDUCE_N)):
        x = _pm_ones(n)
        A = F(2 * (n // 2))
        c = _fuzz_case("sum", d, {"x": x}, axis=0, keepdims=False)
        b = F(float(sum_bound()({"x": x}, np.sum(x), c, 0)))
        assert b >= _worst(lambda ua: (n - 1) * ua * A, u, A), (d, n)
        bm = F(float(sum_bound(mean=True)({"x": x}, np.mean(x), c, 0)))
        assert bm >= _worst(lambda ua: (n * ua + (n - 1) * ua * ua) * A / n, u, A / n), (d, n)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_cumsum_bound_covers_lean(d):
    """Each scan output is a sum over its own prefix (`sum_python` with that prefix's length):
    ops_reduce.cumsum_bound covers it per output, inclusive / exclusive, forward / reverse."""
    import numpy as np

    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_reduce import cumsum_bound
    u = F(acc_u(d))
    x = _pm_ones(257)
    for rev in (False, True):
        for inc in (True, False):
            c = _fuzz_case("cumsum", d, {"x": x}, axis=0, reverse=rev, inclusive=inc)
            b = cumsum_bound({"x": x}, None, c, 0)
            xs = x[::-1] if rev else x
            for k in range(len(x)):
                j = k + 1 if inc else k                     # elements in the prefix
                A = F(int(np.sum(np.abs(xs[:j]))))
                bk = F(float(b[::-1][k] if rev else b[k]))
                assert bk >= _worst(lambda ua: max(j - 1, 0) * ua * A, u, A), (d, rev, inc, k)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_matmul_bound_covers_lean(d):
    """`dot_any`: ops_linalg.mm_bound covers the proved (K u + (K - 1) u^2) sum|a b| for every K
    the generators use, with no condition on K u; conv_bound uses the same coefficient
    (`bounds_gen.dot_coef`) with one more term for the bias."""
    import numpy as np

    from airlean.fuzz.bounds_gen import dot_coef
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_linalg import MM, mm_bound
    u = F(acc_u(d))
    for K in MM + [4608, 16385]:
        a, b = np.ones((1, K)), _pm_ones(K).reshape(K, 1)
        A = F(2 * (K // 2))
        c = _fuzz_case("matmul", d, {"a": a, "b": b})
        w = _worst(lambda ua: (K * ua + (K - 1) * ua * ua) * A, u, A)
        assert F(float(mm_bound({"a": a, "b": b}, a @ b, c, 0)[0, 0])) >= w, (d, K)
        assert F(dot_coef(K, float(u))) * A >= w, (d, K)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_norm_bound_covers_lean(d):
    """`norm2_bound` and `rel_step`: the 2-norm's sum of squares (leaves (x / scale)^2, relative
    error w = (1 + u)^3 - 1) is within c = (n - 1) u (1 + w) + w, its square root within c / (2 - c)
    (c <= 1) or c; then sqrt (4 ulp <= 8 u), the rescaling multiply and the output rounding. Both
    accumulator cases (u, or u / 2 then the output rounding) are covered by
    ops_reduce.norm_bound, up to its float64 evaluation; ord 1 is `sum_python`."""
    import numpy as np

    from airlean.fuzz import gen as G
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_reduce import norm_bound
    u = F(acc_u(d))

    def rel(ua, fin):
        w = (1 + ua) ** 3 - 1
        cc = (n - 1) * ua * (1 + w) + w
        t = cc / (2 - cc) if cc <= 1 else cc
        for e in (8 * u, ua) + fin:                   # rel_step
            t = t + e + t * e
        return t

    for n in sorted(set(G.REDUCE_N)):
        x = np.ones(n)
        r = np.sqrt(n)
        c = _fuzz_case("norm", d, {"x": x}, axis=0, keepdims=False, ord=2)
        b = F(float(norm_bound({"x": x}, r, c, 0))) / F(r)
        assert b >= max(rel(u, ()), rel(u / 2, (u,))) * (1 - F(1, 2 ** 40)), (d, n)
        c1 = _fuzz_case("norm", d, {"x": x}, axis=0, keepdims=False, ord=1)
        b1 = F(float(norm_bound({"x": x}, float(n), c1, 0)))
        assert b1 >= _worst(lambda ua: (n - 1) * ua * n, u, F(n)), (d, n)


def _pack_q(q, bits):
    """Inverse of ops_misc.unpack_q (MLX's LSB-first packing into uint32)."""
    import numpy as np
    b = ((q[..., None] >> np.arange(bits)) & 1).astype(np.uint8).reshape(q.shape[:-1] + (-1,))
    return np.packbits(b, axis=-1, bitorder="little").view("<u4")


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_qmm_bound_covers_lean(d):
    """`affine_chunk`, `tree_abs`, `round_out`: for chunks of at most m terms sharing a scale
    (m <= group size, transposed weights) and any tree over the chunks, the result is within
    ((T + u (A' + T)) with T = (K - m) u (A' + E) + E, E = g_m A'), A' = sum |x| (|s| q + |b|).
    ops_misc.qmm_bound covers every m, both accumulator cases, and computes A' from the packed
    weights (weights with w = s q + b = 0 still get a bound)."""
    import numpy as np

    from airlean.fuzz.core import Case
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_misc import qmm_bound, unpack_q
    u = F(acc_u(d))
    rng = np.random.default_rng(0)
    for bits, gs, K in ((4, 32, 32), (3, 64, 128), (8, 128, 384)):
        N = 3
        q = rng.integers(0, 2 ** bits, (N, K))
        q[0] = 2 ** (bits - 1)                   # s q + b = 0 for row 0: |x w| sums to 0
        sc, bi = np.full((N, K // gs), 0.5), np.full((N, K // gs), -0.25 * 2 ** bits)
        wq = _pack_q(q, bits)
        assert (unpack_q(wq, bits) == q).all()
        x = np.ones((1, K))
        c = Case("quantized_matmul", "mlx", d, {"x": x, "wq": wq, "sc": sc, "bi": bi},
                 params={"group_size": gs, "bits": bits, "transpose": True})
        c._deq = np.repeat(sc, gs, -1) * q + np.repeat(bi, gs, -1)
        b = qmm_bound(c.inputs, None, c, 0)[0]
        Ap = [F(int(np.sum(q[j]))) / 2 + F(K * 2 ** bits, 4) for j in range(N)]

        def proved(m, ua, uo):
            g = ((m * ua + (m - 1) * ua * ua) * (1 + ua) + ua) * (1 + ua) + ua
            t = (K - m) * ua * (1 + g) + g
            return t + uo * (1 + t)
        for j in range(N):
            for m in range(1, gs + 1):
                assert F(float(b[j])) >= max(proved(m, u, 0), proved(m, u / 2, u)) * Ap[j], (d, bits, m)


def test_qmm_cancelling_group_is_covered():
    """The CONFIRMED false positive of the 2026-12-14 smoke (gather_qmm float32, 14x the old
    bound): one outlier makes s = -269.75, b = 809.25, so w = 3 s + b is about 0 for the other 31
    weights. MLX's s * sum(x q) + b * sum(x) (simulated in float32) cancels after rounding; its
    error exceeds the old (K + 4) u sum|x w| + 4 ulp but not the bound in A'."""
    import numpy as np

    from airlean.fuzz import dtypes as D
    from airlean.fuzz.core import Case
    from airlean.fuzz.ops_misc import qmm_bound
    f = np.float32
    q = np.full((1, 32), 3)
    q[0, 9] = 0
    sc, bi = np.array([[-269.75082]], f), np.array([[809.2525]], f)
    deq = (sc.astype(f) * q.astype(f) + bi).astype(np.float64)
    x = D.round_to(np.random.default_rng(3).standard_normal((1, 32)), "float32")
    x[0, 9] = 0.0078125                                  # the outlier's input is small
    acc, tot = f(0), f(0)
    for k in range(32):
        acc, tot = f(acc + f(x[0, k]) * f(q[0, k])), f(tot + f(x[0, k]))
    got = float(f(f(sc[0, 0] * acc) + f(bi[0, 0] * tot)))
    ref = float((x @ deq.T)[0, 0])
    c = Case("quantized_matmul", "mlx", "float32", {"x": x, "wq": _pack_q(q, 2), "sc": sc, "bi": bi},
             params={"group_size": 32, "bits": 2, "transpose": True})
    c._deq = deq
    old = 36 * D.u("float32") * float((np.abs(x) @ np.abs(deq).T)[0, 0]) + 4 * float(D.ulp(np.array(ref), "float32"))
    assert abs(got - ref) > 4 * old
    assert abs(got - ref) <= float(qmm_bound(c.inputs, ref, c, 0)[0, 0])


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_overflow_masks_follow_lean(d):
    """`add_operand_mag`: opbase.sum_overflows marks exactly the rows where
    (1 + (n - 1) u)(1 + w) sum|x| reaches the largest finite value. On every other row the sum and
    dot bounds stay below it, so an overflow of the final rounding is accepted by the comparator
    with the right sign (`inf_accept`)."""
    from airlean.fuzz import dtypes as D
    from airlean.fuzz import gen as G
    from airlean.fuzz.bounds_gen import dot_coef
    from airlean.fuzz.opbase import acc_u, sum_overflows
    u, M = F(acc_u(d)), F(D.max_finite(d))
    for n in sorted(set(G.REDUCE_N)):
        for w, coef in ((0, (n + 2) * u), (u, F(dot_coef(n, float(u))))):
            thr = (1 + (n - 1) * u) * (1 + w)
            A = M / thr
            assert sum_overflows(n, float(A) * (1 + 2 ** -40), d, float(w))
            assert not sum_overflows(n, float(A) * (1 - 2 ** -40), d, float(w))
            assert coef * A < M, (d, n)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_var_bound_covers_lean(d):
    """`varBound_sound` (two-pass variance, mean from `mean_bound`): ops_reduce.var_bound covers
    the proved (n delta^2 + c (S2 + n delta^2)) / N, delta = (n u + (n - 1) u^2) sum|x| / n, then
    the output rounding, for every n and both accumulator cases (it takes the larger of that and
    the unproved bound for updating algorithms, which alone did not cover float16 for n >= 18374
    and bfloat16 for n >= 2246)."""
    import numpy as np

    from airlean.fuzz import gen as G
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_reduce import var_bound
    u = F(acc_u(d))

    def proved(ua):
        w = (1 + ua) ** 3 - 1
        c0 = (n - 1) * ua * (1 + w) + w
        cc = c0 + ua * (1 + c0)
        delta = (n * ua + (n - 1) * ua * ua) * A / n
        return (n * delta * delta + cc * (S2 + n * delta * delta)) / n

    for n in sorted(set(G.REDUCE_N)):
        x = _pm_ones(n)
        S2 = A = F(2 * (n // 2))
        c = _fuzz_case("var", d, {"x": x}, axis=0, keepdims=False, ddof=0)
        bv = F(float(var_bound(False)({"x": x}, np.var(x), c, 0)))
        assert bv >= _worst(proved, u, S2 / n), (d, n)


def _exp_path(t, k, u):
    """Relative factor of a computed exponential exp(-t) after k rescalings (docs/lean.md:
    4 ulp <= 8u per exp, u per argument and per product, |argument error| <= u |argument|)."""
    import math
    return ((1 + 8 * u) * (1 + u)) ** (k + 1) * math.exp(5 * u * t)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_softmax_lse_bounds_cover_lean(d):
    """`rescaled_bound`, `softmax_rescaled`, `round_out`: per row, G sums each exp(x - m) times
    its path factor (R = ceil(n / 128) + 1 rescalings above 4096 terms), beta S =
    (n - 1) u G + (G - S); softmax within (alpha_i + beta) y_i / (1 - beta) (alpha_i: the
    numerator, reciprocal, product and cast), logsumexp within beta / (1 - beta) + 9u (L + lam)
    then two roundings (ops_reduce.lse_bound), log_softmax two more (ops_nn.log_softmax_bound).
    1 <= S' <= (1 + (n - 1) u) G (`rescaled_range`, `add_ge`) also bounds softmax, and keeps the
    bounds finite without beta < 1."""
    import math

    import numpy as np

    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_nn import log_softmax_bound, softmax_bound
    from airlean.fuzz.ops_reduce import lse_bound
    u = acc_u(d)
    rng = np.random.default_rng(0)
    for n in (1, 5, 300, 4097, 9000):
        x = np.round(rng.uniform(-12, 3, (1, n)) * 64) / 64
        m = x.max()
        R = 0 if n <= 4096 else math.ceil(n / 128) + 1
        e = [math.exp(v - m) for v in x[0]]
        S, G = math.fsum(e), math.fsum(ei * _exp_path(m - v, R, u) for ei, v in zip(e, x[0]))
        beta = ((n - 1) * u * G + (G - S)) / S
        y = np.exp(x - m) / S
        sb, lb = softmax_bound(x, y, -1, d), log_softmax_bound(x, x - m - math.log(S), -1, d)
        L = math.log(S)
        r = m + L
        c = _fuzz_case("logsumexp", d, {"x": x}, axis=-1, keepdims=False)
        b = float(lse_bound({"x": x}, np.array([r]), c, 0)[0])
        if beta >= 1:
            assert np.isfinite(sb).all() and np.isfinite(b), (d, n)
            continue
        smax = (1 + (n - 1) * u) * G
        for i in range(n):
            alpha = _exp_path(m - x[0, i], 0, u) * (1 + u) ** 3 - 1
            crude = max(e[i] * (1 + alpha) - y[0, i], y[0, i] - e[i] * (1 - alpha) / smax)
            proved = min((alpha + beta) * y[0, i] / (1 - beta), crude)
            assert sb[0, i] >= proved * (1 - 1e-12), (d, n, i)
        lam = min(beta / (1 - beta), max(L, math.log(smax) - L))     # 1 <= S' <= smax, 1 <= S
        e1 = lam + 9 * u * (L + lam)
        e2 = e1 + u * (abs(r) + e1)
        assert b >= (e2 + u * (abs(r) + e2)) * (1 - 1e-12), (d, n)
        e3 = e2 + u * abs(x[0, 0] - m)
        assert lb[0, 0] >= (e3 + u * (abs(x[0, 0] - r) + e3)) * (1 - 1e-12), (d, n)


@pytest.mark.parametrize("lib", ["mlx", "torch"])
@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_norm_kernel_bounds_cover_lean(d, lib):
    """rms_norm: the sum of squares (`rescaled_bound` with relative u leaves), mean and + eps
    (`round_out`), `rsqrt_rel` then 4 ulp, and three `rel_step`s (x r', the cast, w). layer_norm:
    `mean_bound`, d' = x - m', `var_bound`, + eps, `rsqrt_rel`, `mul_err`, two roundings, w z and
    + b (`round_out`). MLX accumulates in float32 (ops_nn._norm_u)."""
    import math

    import numpy as np

    from airlean.fuzz.core import Case
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_nn import ln_bound, rms_bound
    uo = acc_u(d)
    u = min(uo, 2.0 ** -24) if lib == "mlx" else uo
    for n, eps in ((1, 1e-5), (7, 0.0), (64, 1e-6), (4097, 1e-5)):
        x = _pm_ones(n).reshape(1, n) * 3 + 1
        p = {"eps": eps, "has_w": False, "has_b": True}
        c = Case("rms_norm", lib, d, {"x": x}, params=p)
        S = float(np.sum(x * x))
        q = S / n + eps
        G = (1 + u) * S
        g = (S * ((1 + u) ** 3 - 1) + ((n - 1) * u * G + G - S) * (1 + u) ** 3) / n / q
        g += eps * ((1 + u) ** 2 - 1) / q
        t = g / (2 - 2 * g)
        t = t + 8 * u + 8 * u * t
        for v in (u, uo, uo):
            t = t + v + v * t
        y = x / math.sqrt(q)
        assert (rms_bound({"x": x}, y, c, 0) >= np.abs(y) * t * (1 - 1e-12)).all(), (d, n)
        if n == 1 and eps == 0:
            continue
        A, mean = float(np.sum(np.abs(x))), float(np.mean(x))
        delta = (n * u + (n - 1) * u * u) * A / n
        dd = x - mean
        S2 = float(np.sum(dd * dd))
        w = (1 + u) ** 3 - 1
        c0 = (n - 1) * u * (1 + w) + w
        cv = c0 + u * (1 + c0)
        V = (n * delta * delta + cv * (S2 + n * delta * delta)) / n
        q = S2 / n + eps
        g = (V + u * (q + V)) / q
        if g >= 1:
            continue
        t = g / (2 - 2 * g)
        t = t + 8 * u + 8 * u * t
        rs = 1 / math.sqrt(q)
        z = np.abs(dd) * rs
        e = (delta + u * (np.abs(dd) + delta)) * rs * (1 + t) + z * t
        for v in (u, uo, uo):
            e = e + v * (z + e)
        ref = dd * rs
        e = e + uo * (np.abs(ref) + e)
        c = Case("layer_norm", lib, d, {"x": x}, params=p)
        assert (ln_bound({"x": x, "b": np.zeros(n)}, ref, c, 0) >= e * (1 - 1e-12)).all(), (d, n)


@pytest.mark.parametrize("d", ["float32", "float16", "bfloat16"])
def test_addmm_and_masked_bounds_cover_lean(d):
    """`addmm_bound`: E = (K u + (K - 1) u^2) A (`dot_any`), k = (1 + u)^3 - 1 per side, then
    F + u(|r| + F) twice; ops_linalg.mm_bound covers it. Masked products (block_masked_mm) carry
    w = (1 + u)^3 - 1 (`total`) and two `round_out`s (bounds_gen.masked_coef); segmented and
    gather matmuls are plain dot products (`dot_bound`)."""
    import numpy as np

    from airlean.fuzz.bounds_gen import masked_coef
    from airlean.fuzz.core import Case
    from airlean.fuzz.opbase import acc_u
    from airlean.fuzz.ops_linalg import MM, mm_bound
    u = F(acc_u(d))
    k = (1 + u) ** 3 - 1
    for K in MM + [4608]:
        a, b = np.ones((1, K)), _pm_ones(K).reshape(K, 1)
        A = F(2 * (K // 2))
        for al, be, cv in ((1.0, 1.0, 3.0), (-0.5, 2.0, -1.25), (2.0, 0.0, 7.0)):
            cc = np.full((1, 1), cv)
            ref = al * (a @ b) + be * cc
            c = Case("addmm", "torch", d, {"a": a, "b": b, "c": cc}, params={"alpha": al, "beta": be})
            E = (K * u + (K - 1) * u * u) * A
            Fe = abs(F(al)) * (E + k * (A + E)) + k * abs(F(be) * F(cv))
            for _ in range(2):
                Fe = Fe + u * (abs(F(float(ref[0, 0]))) + Fe)
            assert F(float(mm_bound({"a": a, "b": b, "c": cc}, ref, c, 0)[0, 0])) >= Fe * F(1 - 1e-12), (d, K, al)
        w = (1 + u) ** 3 - 1
        e = (K - 1) * u * (1 + w) + w
        for _ in range(2):
            e = e + u * (1 + e)
        assert F(masked_coef(K, float(u))) >= e * F(1 - 1e-12), (d, K)


# ---------------------------------------------------------------- generated bounds (Bounds/Fuzz.lean)

@pytest.fixture(scope="module")
def boundsgen() -> list:
    lean_bin("boundsgen")
    return ["lake", "exe", "airlean-test", "boundsgen"]


@pytest.mark.lean
def test_bounds_gen_is_generated(boundsgen):
    """airlean/fuzz/bounds_gen.py is what boundsgen prints from the Lean definitions."""
    r = subprocess.run(boundsgen, cwd=LEAN, capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    assert r.stdout == (ROOT / "airlean" / "fuzz" / "bounds_gen.py").read_text(), \
        "regenerate: cd lean && lake exe airlean-test boundsgen > ../airlean/fuzz/bounds_gen.py"


@pytest.mark.lean
def test_bounds_gen_encloses_lean(boundsgen):
    """Every generated function's interval holds the exact rational value of its Lean definition
    (computed by the compiled definition), at points that include zero counts, the formats' unit
    roundoffs and values on both sides of the definitions' conditions."""
    import inspect

    import numpy as np

    from airlean.fuzz import bounds_gen as bg
    fns = [(n, f) for n, f in vars(bg).items()
           if inspect.isfunction(f) and f.__module__ == bg.__name__ and not n.startswith("_")]
    rng = np.random.default_rng(20261214)
    pool = [0.0, 1.0, 2.0, 0.5, 0.999, 1.25, 2.0 ** -24, 2.0 ** -11, 2.0 ** -8, 3e-3, 4097.0, 1e6, 0.1]
    cases = []
    for name, f in fns:
        k = len(inspect.signature(f).parameters)
        for _ in range(40):
            args = [float(rng.choice(pool)) if rng.random() < 0.6 else float(rng.uniform(0, 3) ** 4)
                    for _ in range(k)]
            cases.append((name, args))
    lean = "".join("".join(w.capitalize() if i else w for i, w in enumerate(n.split("_"))) + " " +
                   " ".join("%d/%d" % F(a).as_integer_ratio() for a in args) + "\n" for n, args in cases)
    r = subprocess.run(boundsgen + ["eval"], cwd=LEAN, input=lean, capture_output=True, text=True,
                       timeout=600)
    assert r.returncode == 0, r.stderr
    bad = []
    with np.errstate(all="ignore"):
        for (name, args), line in zip(cases, r.stdout.split(), strict=True):
            lo, hi = (float(v) for v in getattr(bg, "_" + name)(*[bg._pt(a) for a in args]))
            exact = F(line)
            if not ((lo == -np.inf or F(lo) <= exact) and (hi == np.inf or exact <= F(hi))):
                bad.append((name, args, lo, line, hi))
    assert len(fns) > 30 and bad == []


# ---------------------------------------------------------------- links between proofs and code
# The Lean files and docs/lean.md name the Python each definition mirrors and the theorems they
# rest on. These names are the only link from a proof to the code, so a rename must not leave
# them dangling (docs/lean.md, "Not done").
ROOT = LEAN.parent
_LEAN_TEXTS = [ROOT / "docs" / "lean.md", LEAN / "README.md",
               *sorted(p for p in LEAN.glob("*.lean") if p.name != "AIRLean.lean"),
               *sorted((LEAN / "Cmd").glob("*.lean")),
               *sorted((LEAN / "AIRLean").rglob("*.lean"))]
_PY = {"Machine": "tests/sem_ref/machine.py", "TGState": "tests/sem_ref/machine.py",
       "CFunc": "tests/sem_ref/compile.py",
       "order": "airlean/hazard/order.py", "races": "airlean/hazard/races.py",
       "access": "airlean/hazard/access.py", "host": "airlean/hazard/host.py",
       "launch": "airlean/hazard/launch.py", "gpu_error": "airlean/hazard/gpu_error.py",
       "unwritten": "airlean/hazard/unwritten.py", "Verdict": "airlean/hazard/access.py",
       "hazard_ref": "tests/hazard_ref.py", "replay": "airlean/hazard/replay.py",
       "Finding": "airlean/dispatch.py", "apicheck": "airlean/hazard/apicheck.py",
       "FnCompiler": "tests/sem_ref/compile.py",
       "compile": "tests/sem_ref/compile.py", "machine": "tests/sem_ref/machine.py",
       "state": "tests/sem_ref/state.py", "runopts": "airlean/engine/runopts.py",
       "Trace": "airlean/hazard/trace.py", "ops_reduce": "airlean/fuzz/ops_reduce.py",
       "ops_linalg": "airlean/fuzz/ops_linalg.py", "ops_misc": "airlean/fuzz/ops_misc.py",
       "opbase": "airlean/fuzz/opbase.py", "ops_nn": "airlean/fuzz/ops_nn.py",
       "ops_mlx_extra": "airlean/fuzz/ops_mlx_extra.py", "tolerance": "airlean/fuzz/tolerance.py", "hazards": "eval/research/probes/hazards.py",
       "execution": "eval/research/probes/execution.py", "findings": "airlean/engine/findings.py",
       "diffexec": "airlean/gpu/diffexec.py", "gpucheck": "airlean/gpu/check.py",
       "stage_d_ref": "tests/stage_d_ref.py", "premises_ref": "tests/premises_ref.py",
       "dispatch": "airlean/dispatch.py", "assumptions": "airlean/hazard/assumptions.py",
       "bounds_gen": "airlean/fuzz/bounds_gen.py", "ops_index": "airlean/fuzz/ops_index.py",
       "KernelResult": "airlean/checks/overflow.py", "analyze": "airlean/analyze.py",
       "covcheck": "airlean/lean/covcheck.py", "pipeline": "airlean/engine/pipeline.py",
       "Coverage": "airlean/analyze.py", "intrinsics": "tests/sem_ref/intrinsics.py",
       "fp": "tests/sem_ref/fp.py", "leandiff": "tests/leandiff.py", "trim_ref": "tests/trim_ref.py", "nan": "airlean/checks/nan.py",
       "precision": "airlean/checks/precision.py", "nan_search_reference": "tests/nan_search_reference.py",
       "verify_ref": "tests/verify_ref.py", "bindings_ref": "tests/bindings_ref.py", "recording_ref": "tests/recording_ref.py",
       "lean": ("airlean/hazard/lean.py", "airlean/symb/lean.py"),
       "bindings": "airlean/hazard/bindings.py", "triage": "airlean/fuzz/triage.py",
       "classify": "airlean/targets/ggml_audit/classify.py", "driver": "airlean/fuzz/driver.py",
       "boundary": "airlean/fuzz/boundary.py", "large_stride": "airlean/fuzz/large_stride.py",
       "bench": "airlean/dev/bench.py", "runner": "airlean/targets/ggml_audit/runner.py",
       "metamorphic": "airlean/fuzz/metamorphic.py", "observed": "airlean/lean/observed.py",
       "texture": "tests/sem_ref/texture.py", "tensorops": "tests/sem_ref/tensorops.py"}


def _cited():
    import re
    for p in _LEAN_TEXTS:
        for tok in re.findall(r"`([^`\s]+)`", p.read_text()):
            yield p.name, tok


def test_python_names_cited_by_the_proofs_exist():
    """`Machine.rec`, `Order.reaches`, `hazard.load_traces`, `ops_reduce.sum_bound`, ... name
    code that exists (a function, method, field, attribute or module constant), and cited paths
    exist."""
    import re

    import airlean.hazard as hz
    bad = []
    for where, tok in _cited():
        m = re.fullmatch(r"(\w+)\.(\w+)(\(.*\))?", tok)
        if m and m[2] == "py":              # a file name such as `compile.py`, not a member
            continue
        if m and m[1] in _PY:
            files = _PY[m[1]] if isinstance(_PY[m[1]], tuple) else (_PY[m[1]],)
            src = "\n".join((ROOT / f).read_text() for f in files)   # a short name some modules share
            if m[1][0].isupper():       # a class: its body only
                src = src[src.index(f"class {m[1]}"):]
            if not re.search(rf"(def |class |self\.|^\s+){m[2]}\b|^{m[2]}( =|:)", src, re.M):
                bad.append((where, tok))
        elif m and m[1] == "hazard" and not hasattr(hz, m[2]):
            bad.append((where, tok))
        elif re.fullmatch(r"[\w./-]+/[\w.-]*(::\w+)?", tok) and tok.startswith(
                ("airlean/", "tests/", "docs/", ".github/")):
            path, _, test = tok.partition("::")
            if not (ROOT / path).exists() or test and f"def {test}(" not in (ROOT / path).read_text():
                bad.append((where, tok))
    assert bad == []


@pytest.mark.lean
def test_axiom_audit():
    """lean/AxiomAudit.lean: the listed theorems exist and no constant of the library depends on
    an axiom beyond propext, Classical.choice, Quot.sound (docs/lean.md "Axioms")."""
    lean_bin("AIRLean")
    r = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"], cwd=LEAN, capture_output=True, text=True,
                       timeout=600)
    assert r.returncode == 0 and "axiom audit:" in r.stdout, r.stdout[-3000:] + r.stderr[-2000:]


def test_theorems_named_in_docs_are_proved():
    """Every theorem the table of docs/lean.md names is a `theorem` (or `lemma`) in its file."""
    import re
    doc = (ROOT / "docs" / "lean.md").read_text()
    missing = []
    for f, cell in re.findall(r"^\| `([\w/]+)\.lean` \| ([^|]+)\|", doc, re.M):
        src = (LEAN / "AIRLean" / f"{f}.lean").read_text()
        for name in re.findall(r"`([\w.]+)`", cell):
            short = name.rsplit(".", 1)[-1]
            if not re.search(rf"^\s*(private )?(theorem|lemma) (\w+\.)*{short}\b", src, re.M):
                missing.append((f, name))
    assert missing == []


def test_axiom_audit_theorems_and_modules_are_in_docs():
    """Drift guard (M3): every theorem in lean/AxiomAudit.lean and every module under
    lean/AIRLean/ is documented in docs/lean.md."""
    import re
    doc = (ROOT / "docs" / "lean.md").read_text()
    audit = (LEAN / "AxiomAudit.lean").read_text().split("#audit_axioms", 1)[1]
    thms = re.findall(r"^\s+(AIRLean\.[\w.]+)", audit, re.M)
    assert len(thms) >= 500
    missing_thms = [t for t in thms if t.split(".")[-1] not in doc and t not in doc]
    assert missing_thms == [], f"AxiomAudit theorems missing from docs/lean.md: {missing_thms}"
    mods = sorted(str(p.relative_to(LEAN / "AIRLean")) for p in (LEAN / "AIRLean").rglob("*.lean"))
    missing_mods = [m for m in mods if m not in doc and Path(m).name not in doc]
    assert missing_mods == [], f"Lean modules missing from docs/lean.md: {missing_mods}"
