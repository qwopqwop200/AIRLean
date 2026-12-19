"""Finer dedup buckets in airlean/fuzz/triage.py (C11). GPU-free."""
from __future__ import annotations

import numpy as np

from airlean.fuzz.core import Case, OpSpec
from airlean.fuzz.tolerance import Mismatch
from airlean.fuzz.triage import Triage


def _spec(name: str = "cumsum", lib: str = "torch") -> OpSpec:
    return OpSpec(name=name, lib=lib, family="scan", gen=lambda c: None,
                  call=lambda L, a, p, d: None, ref=lambda x, p, c: [],
                  check=lambda g, v, c: [])


def _case(shape, views=None, dtype: str = "float32") -> Case:
    return Case(op="cumsum", lib="torch", dtype=dtype,
                inputs={"x": np.zeros(shape, dtype=np.float32)},
                views=views or {})


def test_different_layouts_same_op_get_distinct_buckets(tmp_path):
    tri = Triage(str(tmp_path), log=lambda s: None)
    spec = _spec()
    m = Mismatch(kind="exact")
    c_contig = _case((8, 16))
    c_trans = _case((16, 8), views={"x": [("transpose", [1, 0])]})
    c_slice = _case((8, 32), views={"x": [("slice", [[None, None, None], [0, 32, 2]])]})

    k_contig = tri.key(spec, c_contig, m)
    k_trans = tri.key(spec, c_trans, m)
    k_slice = tri.key(spec, c_slice, m)
    assert len({k_contig, k_trans, k_slice}) == 3
    assert k_contig[-2:] == ("contig", "small")
    assert k_trans[-2:] == ("transpose", "small")
    assert k_slice[-2:] == ("slice", "small")


def test_different_size_classes_same_op_get_distinct_buckets(tmp_path):
    tri = Triage(str(tmp_path), log=lambda s: None)
    spec = _spec()
    m = Mismatch(kind="exact")
    keys = [
        tri.key(spec, _case((0, 4)), m),
        tri.key(spec, _case((4, 4)), m),
        tri.key(spec, _case((8, 64)), m),
        tri.key(spec, _case((64, 128)), m),
        tri.key(spec, _case((512, 256)), m),
    ]
    assert [k[-1] for k in keys] == ["empty", "tiny", "small", "medium", "large"]
    assert len(set(keys)) == 5


def test_same_layout_and_size_class_still_deduplicate_and_soft_stays_coarse(tmp_path):
    tri = Triage(str(tmp_path), log=lambda s: None)
    spec = _spec()
    m_hard = Mismatch(kind="exact")
    assert tri.key(spec, _case((4, 4)), m_hard) == tri.key(spec, _case((3, 5)), m_hard)

    m_soft = Mismatch(kind="tie")
    assert tri.key(spec, _case((4, 4)), m_soft) == tri.key(spec, _case((512, 256), views={"x": [("transpose", [1, 0])]}), m_soft)
