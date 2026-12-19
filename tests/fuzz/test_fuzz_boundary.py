"""Boundary engine (airlean/fuzz/boundary.py): size pinning, row replication, row counts at the
limits, the rows tiers and preview gate, and the bench's boundary-class cases. GPU-free."""
import numpy as np
import pytest

from airlean.dev import bench
from airlean.fuzz import boundary as B
from airlean.fuzz import gen as G
from airlean.fuzz.core import Case
from airlean.fuzz.ops import registry
from airlean.lean import verdict


def test_ctx_pins_one_size_draw_and_keeps_the_rest_small():
    ctx = B.BoundaryCtx(np.random.default_rng(0), "mlx", target=65537, pin=2)
    a = ctx.size()
    sh = ctx.shape(3)                       # draws 1, 2, 3: the pinned one is dimension 1
    c = ctx.choice(G.REDUCE_N)              # a size pool is a size draw too
    assert a <= B.SMALL_MAX and c <= B.SMALL_MAX
    assert sh[1] == 65537 and max(sh[0], sh[2]) <= B.SMALL_MAX
    assert ctx.choice(["a", "b"]) in ("a", "b") and ctx.draws == 5
    narrow = B.BoundaryCtx(np.random.default_rng(0), "mlx", narrow=True)
    assert narrow.choice(["float32", "bfloat16", "uint8"]) == "uint8"


def test_pinned_size_stays_in_the_generator_range():
    ctx = B.BoundaryCtx(np.random.default_rng(1), "mlx", target=(1 << 22) + 1, pin=0)
    sh = ctx.shape(3, cap=1 << 20)
    assert sh[0] == 1 << 20 and sh[1] == sh[2] == 1        # largest edge within the cap
    ctx = B.BoundaryCtx(np.random.default_rng(1), "mlx", target=65537, pin=0)
    assert ctx.size(G.BOUNDARY) == 8193                     # largest edge within the pool


def test_size_case_is_deterministic_and_pins_the_edge():
    spec = registry()[("mlx", "add")]
    assert B.knobs(spec).sizes >= 1
    plan = B.size_plan([spec], 3)
    for _ in range(5):
        _, seed = next(plan)
        a, b = B.size_case(spec, seed), B.size_case(spec, seed)
        assert a.describe() == b.describe()
        assert B.SIZE_EDGES[seed & 63] in a.logical("x").shape
        assert B.case_bytes(a) > a.nbytes()


def test_replicate_broadcasts_every_input_and_shifts_axes():
    x = np.arange(6, dtype=np.float32).reshape(2, 3)
    c = Case("sum", "mlx", "float32", {"x": x, "s": np.array(2.0, np.float32)},
             views={"x": [("transpose", [1, 0])]}, params={"axis": [0, -1], "keepdims": True})
    r = B.replicate(c, 5)
    assert r.logical("x").shape == (5, 3, 2) and r.logical("s").shape == (5, 1, 1)
    assert np.array_equal(r.logical("x")[4], x.T)
    assert r.params == {"axis": [1, -1], "keepdims": True}
    assert r.inputs["x"] is x                       # the storage stays the original input


def test_replicate_keys_and_reference_rows():
    c = Case("rope", "mlx", "float16", {"x": np.zeros((2, 4), np.float16)}, params={"dims": 4, "axis": 0})
    assert B.replicate(c, 3).params == {"dims": 5, "axis": 1}
    assert B.replicate(c, 3, B.PLANS[1][0]).params == {"dims": 4, "axis": 1}
    w = Case("rms_norm", "mlx", "float16", {"x": np.zeros((2, 4), np.float16), "w": np.ones(4, np.float16)})
    assert set(B.replicate(w, 3).views) == {"x", "w"}
    assert set(B.replicate(w, 3, top=True).views) == {"x"}        # w stays 1-D
    ref = np.array([1.0, np.nan, 2.0])
    assert B._rows_match(np.stack([ref] * 3), ref)
    assert not B._rows_match(np.stack([ref, ref, ref + 1e-9]), ref)
    assert not B._rows_match(np.stack([ref] * 2), ref)
    ints = np.array([2 ** 70, 3], dtype=object)       # integer references are exact Python ints
    assert B._rows_match(np.stack([ints] * 3), ints)


def test_row_counts_cross_each_limit_by_one_row():
    c = Case("abs", "mlx", "float16", {"x": np.zeros(31, np.float16)})
    outs = [np.zeros(31, np.float16)]
    rs = B.row_counts(c, outs, 1 << 50)
    for lim in (B.I32, B.U32):
        for m in (31, 62):                          # elements, bytes: the last row starts past lim
            r = lim // m + 2
            assert r in rs and (r - 1) * m > lim >= (r - 2) * m
    assert set(B.ROW_GRID) <= set(rs) and rs == sorted(rs)
    small = B.row_counts(c, outs, 1 << 30)          # the budget drops the large ones
    assert small and max(small) * 62 <= 1 << 30
    # before a measurement the input counts at its logical size; after one, 1.25 x the peak per row
    assert B.rows_bytes(c, outs, 1000) == 1000 * 124 + (128 << 20)
    assert B.rows_bytes(c, outs, 1000, measured=10.0) == 1000 * 62 + (128 << 20)
    assert B.rows_bytes(c, outs, 1000, measured=100.0) == 1000 * 125 + (128 << 20)


def _fake_child(results):
    calls = []

    def child(python, args, **kw):
        calls.append(args)
        key = ("cpu" if "cpu" in args else "gpu", args[args.index("--R") + 1] if "--R" in args else None)
        return results[key]
    return child, calls


def _sweep(*runs):
    return {"case": "c", "runs": list(runs)}


OK = {"ok": True, "wrong": []}
WRONG = {"ok": False, "wrong": [{"row": 9, "mismatch": {"kind": "value"}}], "n_diff": 2, "first_diff": 9, "last_diff": 10}


@pytest.mark.parametrize("control,cpu,again,preview,tier", [
    (OK, OK, WRONG, True, "confirmed"),
    (OK, OK, WRONG, False, "confirmed"),               # graduated from preview
    (dict(WRONG), OK, WRONG, True, "suspect"),         # control below the limit also wrong
    (OK, dict(WRONG), WRONG, True, "suspect"),         # the CPU backend agrees with the GPU
    (OK, OK, OK, True, "suspect"),                     # not wrong again in a fresh process
])
def test_rows_tiers(monkeypatch, control, cpu, again, preview, tier):
    res = {("gpu", None): _sweep(dict(OK, R=100), dict(WRONG, R=200)),
           ("gpu", 200): _sweep(dict(again, R=200)), ("gpu", 100): _sweep(dict(control, R=100)),
           ("cpu", 200): _sweep(dict(cpu, R=200))}
    child, calls = _fake_child(res)
    monkeypatch.setattr(B, "child", child)
    r = B.check_rows("py", "mlx", "add", 1, max_gb=1, preview=preview)
    assert r["tier"] == tier and r["R"] == 200 and r["control_R"] == 100
    assert r.get("preview_tier") is None
    f = B.finding(r, "py")
    assert f["kind"] == B.PREVIEW_KIND and "--R 200" in f["repro"]


def test_rows_error_tiers(monkeypatch):
    rej = {("gpu", None): _sweep(dict(OK, R=100), {"R": 200, "error": "ValueError: [broadcast] Shape too large"})}
    monkeypatch.setattr(B, "child", _fake_child(rej)[0])
    assert B.check_rows("py", "mlx", "add", 1, max_gb=1)["tier"] == "rejected-at-limit"
    err = {"R": 200, "error": "RuntimeError: Unable to load kernel rope_single_large_float16"}
    internal = {("gpu", None): _sweep(dict(OK, R=100), err), ("gpu", 200): _sweep(err),
                ("gpu", 100): _sweep(dict(OK, R=100)), ("cpu", 200): _sweep(dict(OK, R=200))}
    monkeypatch.setattr(B, "child", _fake_child(internal)[0])
    assert B.check_rows("py", "mlx", "rope", 1, max_gb=1, preview=True)["tier"] == "confirmed"
    monkeypatch.setattr(B, "child", lambda *a, **k: {"case": "c", "skip": "no row replication"})
    assert B.check_rows("py", "mlx", "rope", 1, max_gb=1)["tier"] == "skipped"
    big = {"R": 200, "error": "OverflowError: Integer value 2147483649 is outside the supported range"}
    monkeypatch.setattr(B, "child", _fake_child({("gpu", None): _sweep(dict(OK, R=100), big)})[0])
    assert B.check_rows("py", "mlx", "max", 1, max_gb=1)["tier"] == "rejected-at-limit"
    odd = {"R": 200, "error": "RuntimeError: something else"}
    monkeypatch.setattr(B, "child", _fake_child({("gpu", None): _sweep(dict(OK, R=100), odd)})[0])
    r = B.check_rows("py", "mlx", "max", 1, max_gb=1)
    assert r["tier"] == "suspect" and "something else" in B.finding(r, "py")["message"]


def test_rows_control_that_did_not_run_is_named(monkeypatch):
    res = {("gpu", None): _sweep(dict(OK, R=100), dict(WRONG, R=200)), ("gpu", 200): _sweep(dict(WRONG, R=200)),
           ("gpu", 100): _sweep({"R": 100, "skip": "over the memory budget"}), ("cpu", 200): _sweep(dict(OK, R=200))}
    child, calls = _fake_child(res)
    monkeypatch.setattr(B, "child", child)
    r = B.check_rows("py", "mlx", "add", 1, max_gb=1, preview=True)
    assert r["tier"] == "suspect" and "did not run: over the memory budget" in r["reason"]
    assert all("--max-gb" in a for a in calls)          # every child gets the parent's budget


def test_row_labels_need_version_and_size():
    soft = {"tier": "suspect", "lib": "mlx", "op": "softmax", "R": 44739244, "sweep": {"version": "0.32.4"}}
    assert B.label(soft) == "mlx#4717"
    assert B.label(dict(soft, sweep={"version": "0.32.5"})) == ""  # fixed there
    assert B.label(dict(soft, tier="pass")) == ""


def test_rows_oracle_graduated_from_preview():
    assert B.PREVIEW_KIND not in verdict.decide("verdict tables", {"op": "tables"})["preview"]


def test_runner_replays_boundary_cases():
    from airlean.fuzz.runner import make_case
    spec = registry()[("torch", "sum")]
    seed = next(B.size_plan([spec], 0))[1]
    assert make_case(spec, seed, "torch", "boundary").describe() == B.size_case(spec, seed).describe()


def test_boundary_bench_cases_are_engine_sources():
    """Every benchmark case of the offset / size-limit class runs one of the engine's sources:
    a large-stride probe or large-tensor test (fixed cases, `--list`) or a rows case."""
    from airlean.fuzz import large, large_stride, large_stride_torch
    lines = B.listing("mlx") + B.listing("torch")
    cases = [c for c in bench.registry() if c.path in ("large", "large_stride", "boundary")]
    assert len(cases) >= 4         # public cases; bug folders add their own
    for c in cases:
        if c.path == "large":
            tests = large.TORCH_TESTS if c.params["lib"] == "torch" else large.MLX_TESTS
            assert c.params["test"] in tests and f"  large {c.params['test']}" in lines, c.id
        elif c.path == "large_stride":
            M = large_stride_torch if c.venv.startswith("torch") else large_stride
            for p in c.params["probes"]:
                assert p in M.PROBE_BY_NAME and any(l.startswith(f"  large-stride {p}:") for l in lines), c.id
        else:
            assert (c.params["lib"], c.params["op"]) in registry(), c.id
            assert c.control or any(c.params["known"] == k[-1] for k in B.ROW_KNOWN), c.id
