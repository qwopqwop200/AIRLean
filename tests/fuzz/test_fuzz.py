"""Tests for airlean.fuzz (tolerance policy, references, detector sanity, triage tiers)."""
import math
import os
import sys
from dataclasses import replace

import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from airlean.fuzz import dtypes as D  # noqa: E402
from airlean.fuzz import refmath  # noqa: E402
from airlean.fuzz.tolerance import MARGIN, cmp_exact, cmp_float  # noqa: E402


def test_bf16_rounding_and_ulp():
    x = np.array([1.0, 1.00390625, 1.001953125, -3.0e38, np.nan])
    r = D.round_to(x, "bfloat16")
    assert r[0] == 1.0 and r[1] == 1.0 and r[2] == 1.0  # ties to even
    assert np.isnan(r[4])
    assert D.ulp(np.array([1.0]), "float32")[0] == 2 ** -23
    assert D.ulp(np.array([1.0]), "float16")[0] == 2 ** -10
    assert D.ulp(np.array([0.0]), "float32")[0] == 2 ** -149


def test_bf16_rounding_of_float64_is_not_a_double_rounding():
    # -193.49999 bf16 ulps of 2^53 rounds to -193; through float32 it became -193.5, then -194
    # (a bfloat16 where(m, int64, bf16) result judged against the wrong reference)
    x = np.array([-1742893010435332018.0, 1.0 + 2 ** -8 + 2 ** -30, 1.0 + 2 ** -8 - 2 ** -30, 3.5e38, -np.inf])
    assert D.round_to(x, "bfloat16").tolist() == [-193 * 2.0 ** 53, 1.0 + 2 ** -7, 1.0, np.inf, -np.inf]
    rng = np.random.default_rng(0)
    v = rng.standard_normal(4000) * np.exp2(rng.integers(-140, 120, 4000))
    r = D.round_to(v, "bfloat16")
    bits = r.view(np.uint32)
    for nb in ((bits + 0x10000).view(np.float32), (bits - 0x10000).view(np.float32)):   # the bf16 neighbours
        assert (np.abs(v - r) <= np.abs(v - nb.astype(np.float64)))[r != 0].all()


def test_ulp_just_below_a_power_of_two_is_the_spacing_there():
    # log2 rounds nextafter(2^k, 0) up to k: the spacing was that of 2^k, twice the true one
    for k in (-130, -20, 0, 1, 7, 100):
        x = np.nextafter(2.0 ** k, 0.0)
        assert D.ulp(np.array([x]), "float32")[0] == 2.0 ** (max(k - 1, -126) - 23), k
    assert D.ulp(np.array([0.9999999999999999, -0.0, np.inf, np.nan]), "float16").tolist()[:2] == [2 ** -11, 2 ** -24]


def test_int_wrap():
    assert D.int_wrap(np.array([128, -129, 255], dtype=object), "int8").tolist() == [-128, 127, -1]
    assert D.int_wrap(np.array([256, -1], dtype=object), "uint8").tolist() == [0, 255]
    assert D.int_wrap(np.array([2 ** 70 - 1, -(2 ** 64) - 2, True], dtype=object), "int64").tolist() == [-1, -2, 1]
    assert D.int_wrap(np.array([[2 ** 64 + 5], [-1]], dtype=object), "uint64").tolist() == [[5], [2 ** 64 - 1]]
    assert D.int_wrap(-129, "int8").shape == () and D.int_wrap(np.zeros((2, 0), object), "int16").shape == (2, 0)


def test_cmp_float_specials():
    ref = np.array([1.0, np.nan, np.inf, 1e39, 0.0])
    got = np.array([1.0, np.nan, np.inf, np.inf, -0.0], dtype=np.float32)
    b = np.full(5, 1e-6)
    # 1e39 overflows float32: got inf is fine only if |ref|+bound >= max_finite -> yes
    assert cmp_float(got, ref, b, "float32") == []
    got2 = got.copy()
    got2[1] = 0.0
    ms = cmp_float(got2, ref, b, "float32")
    assert ms and ms[0].kind == "special"
    got3 = got.copy()
    got3[0] = 1.1
    ms = cmp_float(got3, ref, b, "float32")
    assert ms and ms[0].kind == "value" and ms[0].ratio > MARGIN


def test_flush_slack():
    # float32 subnormal result flushed to zero is accepted
    assert cmp_float(np.array([0.0], np.float32), np.array([1e-40]), np.array([0.0]), "float32") == []
    # but not for float16 (Apple GPUs keep half subnormals)
    assert cmp_float(np.array([0.0], np.float16), np.array([1e-6]), np.array([0.0]), "float16")


def test_cmp_exact_ftz():
    assert cmp_exact(np.array([0.0], np.float32), np.array([1e-45]), d="float32") == []
    assert cmp_exact(np.array([np.nan]), np.array([np.nan])) == []
    assert cmp_exact(np.array([1, 2]), np.array([1, 3]))


def test_complex_compare_honours_loose_alternatives_and_nan_bounds():
    """Complex outputs follow the real rules: a loose element accepts anything (FFT intermediate
    overflow), a flushed-input alternative is accepted, a NaN bound accepts any finite value."""
    ref = np.array([3e38 + 0j, 1 + 1j])
    got = np.array([np.inf + 0j, 1 + 1j], np.complex64)
    assert cmp_float(got, ref, np.full(2, 1e-6), "float32")[0].kind == "special"
    assert cmp_float(got, ref, np.full(2, 1e-6), "float32", loose=np.array([True, False])) == []
    flushed = np.array([0j])
    assert cmp_float(flushed.astype(np.complex64), np.array([1e-20 + 0j]), np.array([1e-30]), "float32",
                     alts=[(flushed, np.array([1e-30]))]) == []
    assert cmp_float(np.array([5 + 0j], np.complex64), np.array([1 + 0j]), np.array([np.nan]), "float32") == []


def test_mismatch_reports_the_closest_accepted_reference():
    """The expected value and bound of a mismatch (and of its samples, which the fresh-process
    repro re-checks) are those of the accepted reference closest to the output, with the
    flush allowance included."""
    ms = cmp_float(np.array([5.0, 1.0], np.float32), np.array([1.0, 1.0]), np.array([0.01, 0.01]), "float32",
                   alts=[(np.array([4.0, 7.0]), np.array([0.02, 0.02]))])
    m = ms[0]
    assert m.exp == 4.0 and m.bound == pytest.approx(0.02) and m.ratio == pytest.approx(1 / 0.02)
    assert [(list(s[0]), s[2], s[3]) for s in m.sample] == [([0], 4.0, pytest.approx(0.02))]
    m = cmp_float(np.array([0.0], np.float32), np.array([1e-37]), np.array([0.0]), "float32")[0]
    assert m.bound == D.min_normal("float32") and m.ratio == pytest.approx(1e-37 / D.min_normal("float32"))


def test_zero_d_inputs_keep_their_shape():
    """A 0-d input (a scalar tensor) reaches the device as a 0-d array, not as shape (1,)."""
    from airlean.fuzz import backends
    from airlean.fuzz import gen as G
    from airlean.fuzz.core import Case
    for d in ("float32", "float16", "bfloat16"):
        assert D.round_to(np.array(1.5), d).shape == ()
    pytest.importorskip("torch")
    B = backends.get("torch")
    for d in ("float32", "bfloat16", "int32", "bool"):
        assert tuple(B.array(np.array(1, D.storage_np(d)), d, "cpu").shape) == ()
    c = Case("exp", "torch", "float32", {"x": np.array(2.0, np.float32)})
    assert G.place_special(c, np.random.default_rng(0)).inputs["x"].shape == ()


def test_erfinv_reference():
    import mpmath as mp
    for y in [1e-12, 0.1, 0.5, 0.9, 0.999999, 1 - 2 ** -24, -0.7]:
        assert abs(refmath.erfinv(y) - float(mp.erfinv(y))) <= 4e-16 * abs(float(mp.erfinv(y)))
    assert math.isinf(refmath.erfinv(1.0)) and math.isnan(refmath.erfinv(1.5))


def test_logsumexp_reference():
    a = np.array([[-np.inf, -np.inf], [1.0, np.inf], [0.0, np.log(3.0)]])
    r = refmath.logsumexp(a, axis=1)
    assert r[0] == -np.inf and r[1] == np.inf and abs(r[2] - np.log(4.0)) < 1e-15


# ----------------------------------------------------------------------------- GPU tests

def _has_mlx():
    try:
        import mlx.core as mx  # noqa: F401
        return True
    except Exception:
        return False


gpu = pytest.mark.skipif(not _has_mlx(), reason="mlx not available")


@pytest.mark.gpu
@gpu
def test_correct_ops_have_no_candidates():
    """False-positive control: precise library functions must never produce candidates."""
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.triage import candidate
    reg = registry()
    for op in ("exp", "tanh", "log", "sum", "matmul", "softmax", "layer_norm", "rms_norm", "sdpa", "rope", "fft"):
        spec = reg[("mlx", op)]
        for k in range(6):
            c = make_case(spec, 7000 + k, "mlx")
            r = evaluate(spec, c)
            assert r.error is None, (op, r.error)
            assert candidate(r.mismatches) is None, (op, c.describe(), r.mismatches)


@pytest.mark.gpu
@gpu
def test_detector_flags_injected_bug_and_cpu_check(tmp_path):
    """Inject a 1e-4 relative error (~840 ulp) into exp on the GPU only -> in-process triage
    passes (a)-(d) and fresh-process check refuses to confirm; inject it on both devices -> never
    confirmed."""
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.triage import Triage, candidate
    spec = registry()[("mlx", "exp")]

    def gpu_only(L, a, p, dev, out=None):
        y = L.exp(a["x"])
        return y * (1 + 1e-4) if dev == "gpu" else y

    def both(L, a, p, dev, out=None):
        return L.exp(a["x"]) * (1 + 1e-4)

    bug = replace(spec, call=gpu_only, name="exp_injected")
    case = None
    for k in range(20):
        c = make_case(spec, 100 + k, "mlx")
        c = replace(c, op="exp_injected")
        r = evaluate(bug, c)
        if candidate(r.mismatches) is not None:
            case = c
            break
    assert case is not None
    tri = Triage(str(tmp_path), log=lambda s: None)
    rec = tri.run(bug, case, evaluate(bug, case))
    # passes (a)-(d) in-process; the standalone repro calls the real (un-injected) mx.exp, so the
    # fresh-process check (e) must refuse to confirm it -> SUSPECT
    assert "reproduced 3/3" in rec["reason"] and "CPU backend within tolerance" in rec["reason"], rec["reason"]
    assert rec["tier"] == "suspect" and rec["fresh_process"] == "NOT REPRODUCED"
    assert os.path.exists(rec["repro"])
    bug2 = replace(spec, call=both, name="exp_injected2")
    c2 = replace(case, op="exp_injected2")
    rec2 = Triage(str(tmp_path / "b"), log=lambda s: None).run(bug2, c2, evaluate(bug2, c2))
    assert rec2 is None or rec2["tier"] != "confirmed"


def test_intify_cases_get_an_exact_reference():
    from airlean.fuzz.core import compute_refs, exact_outputs
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    spec = registry()[("torch", "matmul")]
    cases = [make_case(spec, s, "torch") for s in range(40)]
    ex = [c for c in cases if c.exact_ref]
    assert 3 <= len(ex) <= 20                                       # about INTIFY_P of the cases
    assert all(make_case(spec, c.seed, "torch").exact_ref for c in ex)   # replay gives the same case
    c = ex[0]
    ref = compute_refs(spec, c)[0][1]
    assert np.array_equal(ref[0], np.round(ref[0]))                 # integer data, exact sums
    assert exact_outputs([ref[0].astype(np.float32)], ref, c.dtype) == []
    off = ref[0].astype(np.float32).copy()
    off.flat[0] += 1.0                                              # one dropped term of size 1
    ms = exact_outputs([off], ref, c.dtype)
    assert ms and ms[0].kind == "exact" and ms[0].n_bad == 1
    assert not any(make_case(registry()[("torch", "exp")], s, "torch").exact_ref for s in range(20))


def test_intify_bounds_the_unscaled_and_scaled_partial_sums():
    """addmm with |alpha| or |beta| < 1: a kernel may accumulate a@b unscaled, or start from
    beta*c, so every partial sum on the grid of the smallest scale must be exact in the dtype."""
    from airlean.fuzz.core import Case
    from airlean.fuzz.metamorphic import intify
    from airlean.fuzz.ops import registry
    spec = registry()[("mlx", "addmm")]
    n_exact = 0
    for alpha, beta in ((0.5, 1.0), (1.0, 0.5), (-2.0, 0.25)):
        for K in (20, 300, 900):
            c = Case("addmm", "mlx", "bfloat16", {"c": np.zeros((1, 1), np.float32), "a": np.ones((1, K), np.float32),
                                                   "b": np.ones((K, 1), np.float32)}, params={"alpha": alpha, "beta": beta})
            ci, exact = intify(spec, c, np.random.default_rng(K))
            if not exact:
                continue
            a, b, cc = (np.abs(ci.inputs[n].astype(np.float64)) for n in ("a", "b", "c"))
            grid = min(1.0, abs(alpha), abs(beta))
            total = max(1.0, abs(alpha)) * float((a @ b).max()) + max(1.0, abs(beta)) * float(cc.max())
            assert total < 2.0 ** 8 * grid, (alpha, beta, K, total)
            n_exact += 1
    assert n_exact >= 3


def test_special_value_placement_designs():
    from airlean.fuzz import gen as G
    from airlean.fuzz.core import Case
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    x = np.arange(2 * 2000, dtype=np.float32).reshape(2, 2000) + 1
    c = Case("sum", "mlx", "float32", {"x": x.T.copy()}, views={"x": [("transpose", [1, 0])]}, params={"axis": 1})
    pos = set()
    for s in range(60):
        p = G.place_special(c, np.random.default_rng(s))
        a = p.logical("x")
        assert p.views == {} and a.shape == (2, 2000) and p.tag.endswith("+sv")
        bad = np.argwhere(~(a == x))
        assert len(bad) == 1                                       # exactly one special value
        v = a[tuple(bad[0])]
        assert np.isnan(v) or np.isinf(v) or v == 0 or abs(v) < D.min_normal("float32")
        pos.add(int(bad[0][1]))
    assert pos <= {0, 1999, 31, 32, 63, 64, 255, 256, 1023, 1024, 1000} and {0, 1999} <= pos
    assert G.place_special(Case("x", "mlx", "int32", {"x": np.zeros(4, np.int32)}), np.random.default_rng(0)) is None
    spec = registry()[("torch", "softmax")]
    assert all(make_case(spec, s, "torch", "special").tag.endswith("+sv") for s in range(20))
    assert not any("+sv" in make_case(spec, s, "torch").tag for s in range(60))   # opt-in: old seeds keep their cases
    from airlean import verdict
    assert "special-values" not in verdict.decide("verdict tables", {"op": "tables"})["preview"]


def test_unspecified_nan_semantics_are_soft():
    from airlean.fuzz.core import Case, OpSpec, evaluate
    from airlean.fuzz.opbase import exact_check

    spec = OpSpec("fake", "torch", "reduce", gen=None, call=None, ref=lambda x, p, c: [np.nanmax(x["x"], keepdims=True)],
                  check=exact_check(), nan_semantics="unspecified")
    c = Case("fake", "torch", "float32", {"x": np.array([1.0, np.nan, 3.0], np.float32)})
    import airlean.fuzz.core as core
    orig = core.run_device
    try:
        core.run_device = lambda spec, case, dev, sentinel_shapes=None: ([np.array([np.nan], np.float32)], None)
        ms = evaluate(spec, c, sentinel=False).mismatches
        assert ms and all(m.kind == "semantics" for m in ms)
        ms = evaluate(replace(spec, nan_semantics="propagate"), c, sentinel=False).mismatches
        assert ms and ms[0].kind == "exact"
    finally:
        core.run_device = orig


def test_determinism_oracle(monkeypatch, tmp_path):
    import airlean.fuzz.core as core
    from airlean.fuzz import runner as R
    from airlean.fuzz.core import Case
    from airlean.fuzz.ops import registry
    from airlean.fuzz.triage import Triage
    from airlean.fuzz.runner import Stats
    outs = []
    monkeypatch.setattr(core, "run_device", lambda spec, case, dev, sentinel_shapes=None: (outs.pop(0), None))
    monkeypatch.setattr(R, "versions", lambda lib: {lib: "x"})        # no mlx needed
    spec = registry()[("mlx", "sum")]
    c = Case("sum", "mlx", "float32", {"x": np.ones(4, np.float32)}, seed=5)
    nan2 = np.array([np.nan], np.float32).view(np.uint32) | 1          # another NaN payload
    outs[:] = [[np.array([1.0, np.nan], np.float32)], [np.array([1.0, nan2.view(np.float32)[0]], np.float32)],
               [np.array([1.0, np.nan], np.float32)]]
    assert R.nondeterminism(spec, c) is None                           # NaN payloads are not compared
    outs[:] = [[np.array([0.0, 2.0], np.float32)], [np.array([-0.0, 2.0], np.float32)],
               [np.array([0.0, 2.0], np.float32)]]
    assert R.nondeterminism(spec, c) == (0, 1, 0)                      # signed zero differs bit for bit
    tri, st = Triage(str(tmp_path), log=lambda s: None), Stats()
    outs[:] = [[np.array([1.0], np.float32)], [np.array([1.5], np.float32)], [np.array([1.0], np.float32)]] * 2
    rec = R._determinism_case(spec, c, tri, st, lambda s: None)
    assert rec["tier"] == "suspect" and rec["kind"] == "nondeterminism"
    assert R._determinism_case(spec, c, tri, st, lambda s: None) is None and rec["hits"] == 2
    assert R._atomic(registry()[("torch", "index_add")]) and not R._atomic(spec)
    assert R._determinism_case(registry()[("torch", "index_add")], c, tri, st, lambda s: None) is None


def test_determinism_skips_documented_nondeterministic_backward():
    from airlean.fuzz import runner as R
    from airlean.fuzz.ops import registry
    reg = registry()
    assert all(k in reg for k in R.DET_DOCUMENTED)
    assert R._atomic(reg[("torch", "grad_embedding_bag")]) and not R._atomic(reg[("torch", "sum")])


def test_resume_keys_match_the_triage_keys(tmp_path):
    """A restarted worker (diff or metamorphic loop) reloads the earlier records under the keys
    Triage / MetaTriage would give them: ties under dtype '*', metamorphic records under their
    relation (never as a diff finding of the same kind), agree records under their known label."""
    import json
    from airlean.fuzz import metamorphic as M
    from airlean.fuzz import runner as R
    recs = [
        {"id": "t", "lib": "torch", "op": "sort", "dtype": "float16", "mismatch": {"kind": "tie"}, "hits": 1},
        {"id": "m", "lib": "torch", "op": "sum", "dtype": "int8", "mismatch": {"kind": "exact"}, "hits": 1,
         "kind_detail": "metamorphic", "relation": "layout", "relation_class": "exact"},
        {"id": "r", "lib": "torch", "op": "mean", "dtype": "float32", "mismatch": {"kind": "exact"}, "hits": 1,
         "relation": "batch", "relation_class": "round"},
        {"id": "v", "lib": "torch", "op": "conv2d", "dtype": "float32", "mismatch": {"kind": "value"}, "hits": 1,
         "kind_detail": "value", "relation": "layout", "relation_class": "round"},
        {"id": "v6", "lib": "torch", "op": "add", "dtype": "float32", "mismatch": {"kind": "value"}, "hits": 1,
         "layout_bucket": "contig", "size_bucket": "small"},
        {"id": "b", "lib": "torch", "op": "x", "tier": "suspect", "mismatch": {}, "hits": 1, "dtype": ""},
    ]
    (tmp_path / "findings.jsonl").write_text("".join(json.dumps(r) + "\n" for r in recs))
    agree = {"id": "a", "lib": "torch", "op": "exp", "dtype": "float32", "mismatch": {"kind": "special"},
             "hits": 1, "known": "K1"}
    (tmp_path / "agree.jsonl").write_text(json.dumps(agree) + "\n")
    want = {("torch", "sort", "*", "tie"), ("torch", "sum", "meta", "layout", "int8", "exact"),
            ("torch", "mean", "meta", "batch", "float32", "round", "round"),
            ("torch", "conv2d", "float32", "value"),
            ("torch", "add", "float32", "value", "contig", "small"),
            ("agree", "torch", "exp", "known", "K1")}
    _, tri = R.run("torch", ["sort"], budget_s=0, outdir=str(tmp_path), log=lambda s: None)
    _, mt = M.run("torch", ["sort"], budget_s=0, outdir=str(tmp_path), log=lambda s: None)
    for seen in (tri.seen, mt.seen):
        assert want <= set(seen)
        assert ("torch", "sum", "int8", "exact") not in seen

    # _split_ranges can isolate the upper half and final index
    from airlean.fuzz.minimise import _split_ranges
    assert (1, 2) in _split_ranges(2, 1)
    assert (0, 2) not in _split_ranges(2, 1)
def test_each_op_is_registered_once():
    """A second registration under the same (lib, name) would silently replace the first op's
    generator and oracle: register() refuses it, so building the catalog proves uniqueness."""
    from airlean.fuzz import opbase
    from airlean.fuzz.ops import registry
    spec = registry()[("torch", "bitwise_and")]
    with pytest.raises(ValueError, match="registered twice"):
        opbase.register(spec)
    assert registry()[("torch", "bitwise_and")] is spec


@gpu
def test_fp_quant_generators_reach_partial_groups_and_broadcast_gather():
    """The fp quantized-matmul generators reach the shapes behind two MLX loader bugs (nvfp4
    K or N an odd multiple of 16: triage/mlx-fp-quantized-loader-column-oob) and gather_qmm
    with lhs_indices omitted and x broadcast against sorted rhs_indices
    (triage/mlx-gather-qmm-sorted-broadcast-x); their reference agrees with MLX's CPU stream."""
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.triage import candidate
    reg = registry()
    seen = set()
    for op in ("fp_quantized_matmul", "fp_gather_qmm"):
        spec = reg[("mlx", op)]
        for k in range(60):
            c = make_case(spec, 500 + k, "mlx")
            p, K = c.params, c.inputs["x"].shape[-1]
            feats = set()
            if p["mode"] == "nvfp4" and K % 32 == 16:
                feats.add("k16")
            if not p["transpose"] and p["mode"] == "nvfp4" and c.inputs["sc"].shape[-1] % 2:
                feats.add("n16")        # transpose=False: scales (K, N / 16)
            if p.get("bcast"):
                feats.add("bcast")
            if feats - seen:
                r = evaluate(spec, c, dev="cpu")
                assert r.error is None and candidate(r.mismatches) is None, (op, c.describe(), r.mismatches)
                seen |= feats
    assert seen == {"k16", "n16", "bcast"}, seen


@gpu
def test_affine_gather_qmm_reaches_every_index_layout():
    """mx.gather_qmm in affine mode (docs/benchmark.md coverage): transpose True and False, general
    lhs/rhs indices, sorted rhs indices, and x broadcast against sorted rhs_indices with
    lhs_indices omitted; the float64 reference agrees with MLX's CPU stream on each."""
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.triage import candidate
    spec = registry()[("mlx", "gather_qmm")]
    seen = set()
    for k in range(80):
        c = make_case(spec, 900 + k, "mlx")
        f = (c.params["kind"], c.params["transpose"])
        if f not in seen:
            r = evaluate(spec, c, dev="cpu")
            assert r.error is None and candidate(r.mismatches) is None, (c.describe(), r.mismatches)
            seen.add(f)
    assert seen == {(k, t) for k in ("general", "sorted", "bcast") for t in (True, False)}, seen
