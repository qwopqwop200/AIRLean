"""Coverage-gap families (airlean/fuzz/ops_cov_torch.py, ops_cov_mlx.py): generators build valid
cases, the references are self-consistent, the CPU backend passes the checks, the known-bug
table and the metamorphic relations cover the new ops. CPU only."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from airlean.fuzz import dtypes as D  # noqa: E402
from airlean.fuzz import metamorphic as M  # noqa: E402
from airlean.fuzz.core import Case, compute_refs, evaluate  # noqa: E402
from airlean.fuzz.ops import registry  # noqa: E402
from airlean.fuzz.runner import make_case  # noqa: E402
from airlean.fuzz.triage import candidate  # noqa: E402

MODS = {"torch": "ops_cov_torch", "mlx": "ops_cov_mlx"}


def _specs(lib):
    return [s for (l, _), s in sorted(registry().items()) if l == lib and s.gen.__module__.endswith(MODS[lib])]


def _have(mod):
    try:
        __import__(mod)
        return True
    except Exception:
        return False


def test_families_registered():
    t = {s.name for s in _specs("torch")}
    m = {s.name for s in _specs("mlx")}
    for n in ("grad_gelu", "grad_prelu", "grad_grid_sample", "grad_pad", "max_unpool2d", "sort_dt", "topk_dt",
              "t_eq", "t_gcd", "cat", "addcdiv"):
        assert n in t, n
    for n in ("m_equal", "m_divmod", "m_where", "m_gather", "m_scatter_op", "m_put_along", "gated_delta"):
        assert n in m, n


@pytest.mark.parametrize("lib", ["torch", "mlx"])
def test_generators_and_references(lib):
    pytest.importorskip("mlx.core" if lib == "mlx" else lib)
    for s in _specs(lib):
        for seed in range(4):
            c = make_case(s, 500 + seed, lib)
            assert c.dtype in s.dtypes or not s.dtypes, (s.name, c.dtype)
            v = compute_refs(s, c)
            assert v and v[0][1], s.name
            if s.name in ("sort_dt", "argsort_dt", "topk_dt"):
                continue      # the reference is a tie-aware descriptor, not an output
            # the reference passes its own check
            assert s.check([np.asarray(r) for r in v[0][1]], v, c) == [], (s.name, seed)


@pytest.mark.parametrize("lib", ["torch", "mlx"])
def test_cpu_backend_passes(lib):
    if not _have("torch" if lib == "torch" else "mlx.core"):
        pytest.skip(lib + " not installed")
    bad = []
    for s in _specs(lib):
        if lib == "torch" and s.name.startswith(("t_lt", "t_le", "t_gt", "t_ge", "t_logical")):
            continue        # the CPU has no uint16 / uint32 / uint64 kernels for these
        for seed in range(3):
            c = make_case(s, 900 + seed, lib)
            r = evaluate(s, c, dev="cpu", sentinel=False)
            if r.ref_error or (r.error and "not implemented" not in r.error) or candidate(r.mismatches):
                bad.append((s.name, seed, r.ref_error, r.error, r.mismatches[:1]))
    assert not bad, bad


def test_cmp_scalars_are_never_subnormal():
    # the GPU flushes a float32 / bfloat16 subnormal Python scalar to 0 (no flushed variant
    # covers params), so the generators never draw one
    for lib, op in (("torch", "t_ne"), ("mlx", "m_not_equal")):
        s = registry()[(lib, op)]
        for seed in range(200):
            c = make_case(s, seed, lib)
            sv = c.params.get("s")
            if isinstance(sv, float) and c.dtype in ("float32", "bfloat16"):
                assert not (0 < abs(sv) < D.min_normal(c.dtype)), (lib, seed, sv)


def test_mlx_cmp_accepts_flushed_and_ieee_subnormal_compare():
    s = registry()[("mlx", "m_less")]
    x = np.array([1e-40, -1e-40, 0.0, 1.0], np.float32)
    y = np.array([0.0, 0.0, 1e-40, 1.0], np.float32)
    c = Case("m_less", "mlx", "float32", {"x": x, "y": y}, params={"s": None})
    v = compute_refs(s, c)
    ieee = np.less(x.astype(np.float64), y.astype(np.float64))
    ftz = np.array([False, False, False, False])
    assert s.check([ieee], v, c) == [] and s.check([ftz], v, c) == []
    assert s.check([np.array([True, True, True, True])], v, c)


def test_mlx_scatter_reference_integer_duplicates_wrap():
    s = registry()[("mlx", "m_scatter_op")]
    x = np.array([120, 0, 0], np.int8)
    c = Case("m_scatter_op", "mlx", "int8",
             {"x": x, "i0": np.array([0, 0, 2], np.int32), "i1": np.zeros(1, np.int32), "i2": np.zeros(1, np.int32),
              "v": np.array([5, 10, -3], np.int8)},
             dtypes={"i0": "int32", "i1": "int32", "i2": "int32"}, params={"sel": [0], "k": 1, "op": "add"})
    r = s.ref(c.inputs, c.params, c)[0]
    assert r.tolist() == [-121, 0, -3]


def test_gated_delta_reference_matches_naive_loop():
    from airlean.fuzz.ops_cov_mlx import gd_forward
    rng = np.random.default_rng(0)
    B, T, H, Dk, Dv = 1, 3, 2, 4, 3
    k = rng.standard_normal((B, T, H, Dk))
    k /= np.linalg.norm(k, axis=-1, keepdims=True)
    x = {"q": rng.standard_normal((B, T, H, Dk)), "k": k, "v": rng.standard_normal((B, T, H, Dv)),
         "g": rng.uniform(0.5, 1, (B, T, H)), "b": rng.uniform(0, 1, (B, T, H))}
    o, S, _, _ = gd_forward(x, {"h0": False})
    St = np.zeros((B, H, Dv, Dk))
    for t in range(T):
        for h in range(H):
            St[0, h] *= x["g"][0, t, h]
            kv = St[0, h] @ k[0, t, h]
            St[0, h] += np.outer((x["v"][0, t, h] - kv) * x["b"][0, t, h], k[0, t, h])
            assert np.allclose(o[0, t, h], St[0, h] @ x["q"][0, t, h])
    assert np.allclose(S, St)


def test_metamorphic_relations_for_new_families():
    reg = M.annotate(registry())
    for key in (("torch", "t_eq"), ("torch", "max_unpool2d"), ("torch", "sort_dt"), ("mlx", "m_where"),
                ("mlx", "m_gather"), ("mlx", "m_equal")):
        rels = {r.name: r.cls for r in reg[key].metamorphic}
        assert rels.get("layout") == "exact", key
    assert {r.name for r in reg[("torch", "t_gcd")].metamorphic} == {"layout"}
    for key in (("torch", "grad_gelu"), ("mlx", "gated_delta")):
        assert all(r.cls == "round" for r in reg[key].metamorphic), key
    built = 0
    for lib, ops in (("torch", "t_eq,max_unpool2d,sort_dt,addcmul"), ("mlx", "m_where,m_gather,m_equal")):
        for s in M.select(lib, ops.split(",")):
            for k in range(3):
                mc = M.make_meta_case(s, 31 + k, lib)
                if mc is not None:
                    built += 1
                    for v in mc.variants:
                        v.case.describe()
    assert built > 0
