"""Large-stride family: automatic confirmation of 32-bit index-overflow bugs in MLX ops.

The static audit (`python -m airlean.checks.overflow`) names 32-bit products such as `bi * src_ld` or
`row * in_vec_size_w` that can wrap, but cannot tell whether a public op reaches them. One recipe
confirms such a bug; this module automates it per op:

* one operand is a view (`mx.as_strided`) into a 2-4 GiB buffer whose row / sequence / head /
  batch stride L is chosen from the kernel's tile shape: the largest in-tile row offset (or
  per-step offset) `mult * L` crosses INT32_MAX (UINT32_MAX for `uint` indexing) by a few
  elements, `stride_pair()`;
* the paired control uses the largest L that keeps `mult * L + width - 1` at or below the limit;
* the data are small integers / 0-1 values and the reference is exact: computed in int64 from
  the logical view (read back from what was written into the buffer, `simulate()`) or, for
  attention and quantized ops, an analytic value (designs give exact dyadic results);
* the CPU stream on the same view and the GPU on a contiguous copy of the view are run too;
* when the wrapped address (exact - 2^32) lands inside the buffer, a "landing" layout puts it
  there: the trigger run leaves it 0 (differs from the right value, "flip"), the `same` run
  writes the right value there, which must make the output right again.

Tiering (`check_probe`, every run in a fresh process, one at a time):
  CONFIRMED  trigger wrong past the limit (its largest row offset is over it); control exact
             (at or below it); CPU stream or contiguous copy exact; the trigger is wrong again in
             another fresh process at the same output positions; and, for a landing layout, the
             `same` run exact. Lean decides it from the runs (airlean/lean/observed.py, path
             "large-stride").
  SUSPECT    the trigger is wrong but one of the other conditions fails.
  pass       the trigger is exact (nothing reported).
  skipped    the probe needs more than --max-gb (default 4.5 GB).
CONFIRMED findings get the KnownBug label of airlean.fuzz.triage (ops `ls_<family>`); a CONFIRMED
finding without a label is a new bug candidate.

    python -m airlean.fuzz.large_stride [--python PY] [--probes GLOB,..] [--max-gb 4.5]
                                        [--out findings.jsonl] [--list]
    python -m airlean.fuzz.large_stride --run PROBE MODE      (one run in this process)

Also `airlean dev fuzz --lib mlx --oracle large-stride [--ops FAMILY|PROBE,...]` and the bench path
`large_stride` (airlean/dev/bench.py).
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import sys
import time
from dataclasses import dataclass, field

import numpy as np

from airlean.engine import loadwait
from airlean.fuzz.driver import result_child
from airlean.lean import observed

I32 = (1 << 31) - 1
U32 = (1 << 32) - 1
TWO32 = 1 << 32
BUF_W = 1 << 16            # buffer row width (elements); the buffer is (rows, BUF_W)
ESIZE = {"bfloat16": 2, "float16": 2, "uint8": 1, "int8": 1, "bool": 1, "uint32": 4, "int32": 4,
         "float32": 4}


def stride_pair(mult: int, width: int = 1, limit: int = I32, align: int = 1) -> tuple:
    """(trigger, control) values of the varied stride L for an offset `mult * L` (+ up to
    `width - 1` in the same row):
      trigger: the smallest multiple of `align` with mult * L > limit (crosses by < mult * align);
      control: the largest multiple of `align` with mult * L + width - 1 <= limit."""
    if mult < 1 or width < 1 or align < 1:
        raise ValueError("mult, width and align must be >= 1")
    t = limit // mult + 1
    t = -(-t // align) * align
    c = (limit - width + 1) // mult
    c = c // align * align
    return t, c


@dataclass(frozen=True)
class Probe:
    name: str
    op: str                 # family: matmul addmm bmm qmm gather_qmm sdpa compile sort
    kind: str               # layout / call inside the family
    mult: int               # largest row index (or step count) multiplying the stride
    width: int              # elements read after the row start in that row (control bound)
    limit: int = I32        # I32: int offsets; U32: uint offsets
    dtype: str = "bfloat16"
    landing: bool = False   # in-buffer landing layout (flip / same runs)
    align: int = 1
    params: tuple = ()      # extra (key, value) pairs
    note: str = ""

    def P(self, k, d=None):
        return dict(self.params).get(k, d)

    def pair(self) -> tuple:
        return stride_pair(self.mult, self.width, self.limit, self.align)


def _p(name, op, kind, mult, width, **kw):
    params = tuple(sorted(kw.pop("params", {}).items()))
    return Probe(name, op, kind, mult, width, params=params, **kw)


# Tile shapes (MLX 0.32.5 / main b38ebf4, Apple M4 Pro):
#   gemv: TM = 4 rows per thread (row 3 at 3L, gemv.h:178/191); gemv_t / gemv_wide use 64-bit rows
#   steel GEMM bm64 bn64 bk16: loader rows bi < 32 (A, B^T), < 16 (B, A^T); K step BK = 16 rows
#   steel attention bq32 bk32: rows bi < 32 of a K/V/Q block, key-block step 32 rows
#   sdpa_vector: BN = 32 keys per step; mask offsets in int
#   block_masked_mm: 32 block rows / K blocks, mask strides narrowed to int on the host
#   quantized qmm_n loader: bi * N * bytes_per_pack (rows bi < BK = 32)
PROBES = [
    # -- matmul (bfloat16)
    _p("matmul_gemv_a", "matmul", "gemv_a", 3, 64, note="a @ v, a (4, 64) rows L apart"),
    _p("matmul_gemv_tail", "matmul", "gemv_tail", 3, 8, note="a @ v, a (4, 8): K remainder path"),
    _p("matmul_gemv_vat", "matmul", "gemv_vat", 3, 64, note="v @ a.T, same gemv kernel"),
    _p("matmul_gemv_t", "matmul", "gemv_t", 3, 64, note="v @ a, a (4, 64) rows L apart: gemv_t (size_t rows)"),
    _p("matmul_steel_a", "matmul", "steel_a", 31, 64, note="a (32, 64) @ b, A rows L apart"),
    _p("matmul_steel_b", "matmul", "steel_b", 15, 64, note="a @ b (16, 64), B rows L apart"),
    _p("matmul_steel_ta", "matmul", "steel_ta", 15, 64, note="a.T @ b, a (16, 64) rows L apart"),
    _p("matmul_steel_tb", "matmul", "steel_tb", 31, 16, note="a @ b.T, b (32, 16) rows L apart"),
    _p("matmul_steel_b_step", "matmul", "steel_b_step", 16, 64,
       note="a @ b (17, 64): only the K step BK * L crosses (loader tile_stride)"),
    _p("matmul_steel_ta_step", "matmul", "steel_ta_step", 16, 64,
       note="a.T @ b, a (17, 64): only the K step crosses"),
    # -- addmm
    _p("addmm_steel_c", "addmm", "steel_c", 48, 64, note="addmm C (49, 64) rows L apart, steel epilogue"),
    _p("addmm_gemv_t", "addmm", "gemv_t", 63, 1, dtype="float16", note="M = 1, C columns L apart"),
    _p("addmm_gemv_wide", "addmm", "gemv_wide", 63, 2, dtype="float16", note="M = 2, gemv_wide, C columns L apart"),
    _p("addmm_gemv_n1", "addmm", "gemv_n1", 63, 1, dtype="float16",
       note="N = 1 (gemv), C rows L apart (strides (L, L))"),
    # -- block_masked_mm (bool masks, block 32, float16 operands)
    _p("bmm_out_mask", "bmm", "out", 31, 4, dtype="bool", landing=True, note="mask_out (32, 4) rows L apart"),
    _p("bmm_lhs_mask", "bmm", "lhs", 31, 1, dtype="bool", note="mask_lhs (32, 1) rows L apart"),
    _p("bmm_lhs_mask_step", "bmm", "lhs_step", 31, 1, dtype="bool",
       note="mask_lhs (1, 32) columns L apart: K-block step"),
    _p("bmm_rhs_mask_step", "bmm", "rhs_step", 31, 1, dtype="bool", note="mask_rhs (32, 1) rows L apart: K-block step"),
    _p("bmm_gemv_out_mask", "bmm", "gemv_out", 31, 1, dtype="bool", note="N = 1 (gemv_masked), mask_out rows L apart"),
    _p("bmm_operand_a", "bmm", "operand_a", 31, 64, dtype="float16", note="a (32, 64) rows L apart (steel loader)"),
    _p("bmm_gemv_a", "bmm", "gemv_a", 3, 64, dtype="float16",
       note="N = 1 (gemv_masked), a (4, 64) rows L apart: in-tile row 3 (gemv_masked.h)"),
    # -- sdpa (float16, head dim 64)
    _p("sdpa_vec_v_step", "sdpa", "vec_v_step", 32, 64, dtype="float16", note="qL 1, V seq stride S, key 32"),
    _p("sdpa_vec_k_step", "sdpa", "vec_k_step", 32, 64, dtype="float16", note="qL 1, K seq stride S, key 32"),
    _p("sdpa_vec_mask_kv", "sdpa", "vec_mask_kv", 31, 1, dtype="bool", landing=True,
       note="qL 1, bool mask key stride S, key 31"),
    _p("sdpa_vec_mask_kv_step", "sdpa", "vec_mask_kv_step", 32, 1, dtype="bool", landing=True,
       note="qL 1, bool mask key stride S, key 32: second step"),
    _p("sdpa_vec_mask_q", "sdpa", "vec_mask_q", 7, 8, dtype="bool", landing=True,
       note="qL 8, bool mask query stride S"),
    _p("sdpa_vec2pass_mask_q", "sdpa", "vec2pass_mask_q", 7, 1024, dtype="bool", landing=True,
       note="qL 8, kL 1024 (sdpa_vector_2pass), mask query stride S"),
    _p("sdpa_vec_mask_head", "sdpa", "vec_mask_head", 31, 8, dtype="bool", landing=True,
       note="32 heads, bool mask head stride S"),
    _p("sdpa_full_v", "sdpa", "full_v", 31, 64, dtype="float16", note="qL 32, V seq stride L, row 31"),
    _p("sdpa_full_v_step", "sdpa", "full_v_step", 32, 64, dtype="float16", note="qL 32, V seq stride L, key block step"),
    _p("sdpa_full_k", "sdpa", "full_k", 31, 64, dtype="float16", note="qL 32, K seq stride L, row 31"),
    _p("sdpa_full_q", "sdpa", "full_q", 31, 64, dtype="float16", note="qL 32, Q seq stride L, row 31 (steel Q loader)"),
    _p("sdpa_full_mask_q", "sdpa", "full_mask_q", 31, 32, dtype="bool",
       note="qL 32, bool mask query stride L (64-bit mask offsets)"),
    # -- compile (uint8, uint indexing)
    _p("compile_2d", "compile", "c2d", 63, 8, limit=U32, dtype="uint8", landing=True,
       note="compiled (t + 1) * 2 on a (64, 8) view, rows L apart"),
    _p("compile_3d_binary", "compile", "c3d", 63, 8, limit=U32, dtype="uint8", landing=True,
       note="compiled a * 3 + b, a (2, 32, 8) view"),
    # -- sort / argsort (uint8, axis 0)
    _p("sort_axis_stride", "sort", "axis_stride", 1, 8, dtype="uint8",
       note="(2, 8) view, axis-0 stride itself > INT32_MAX"),
    _p("sort_single_block", "sort", "single", 63, 8, dtype="uint8", landing=True,
       note="(64, 8) view, (n - 1) * stride > INT32_MAX"),
    _p("sort_multi_block", "sort", "multi", 4095, 8, dtype="uint8", note="(4096, 8) view, merge sort"),
]

# quantized ops: the "stride" is the weight-row index (transpose=True: rows of 2048 bytes) or N
# (transpose=False: loader row offset bi * N, 4-bit)
for _mode in ("affine", "mxfp4"):
    for _m in (1, 2, 16, 32):
        PROBES.append(_p(f"qmm_t_{_mode}_m{_m}", "qmm", "qmm_t", 2048, 2048, dtype="uint32",
                         landing=(_mode == "affine" and _m == 2),
                         params={"mode": _mode, "M": _m},
                         note=f"quantized_matmul transpose=True, M = {_m}, weight row at byte >= 2^31"))
PROBES.append(_p("qmm_t_affine_batched", "qmm", "qmm_t", 2048, 2048, dtype="uint32",
                 params={"mode": "affine", "M": 16, "batch": 2},
                 note="quantized_matmul transpose=True, x (2, 16, K): qmm_t"))
for _mode, _ms in (("affine", (1, 2, 4, 16)), ("mxfp4", (2, 16))):
    for _m in _ms:
        PROBES.append(_p(f"qmm_n_{_mode}_m{_m}", "qmm", "qmm_n", 31, 64, dtype="uint32", align=64,
                         landing=(_mode == "affine" and _m == 4),
                         params={"mode": _mode, "M": _m},
                         note=f"quantized_matmul transpose=False, K = 32, M = {_m}: loader row 31 at 31 * N"))
PROBES.append(_p("qmm_n_affine_8bit_m4", "qmm", "qmm_n", 31, 64, dtype="uint32", align=64,
                 params={"mode": "affine", "M": 4, "bits": 8},
                 note="quantized_matmul transpose=False, 8-bit, K = 32, M = 4: loader row 31 at 31 * N"))
PROBES.append(_p("qmm_n_affine_step_m4", "qmm", "qmm_n", 32, 64, dtype="uint32", align=64,
                 params={"mode": "affine", "M": 4, "K": 64},
                 note="quantized_matmul transpose=False, K = 64, M = 4: only the K step BK * N crosses "
                      "(rows bi * N stay below)"))
for _m in (1, 2, 16, 32):
    PROBES.append(_p(f"gather_qmm_m{_m}", "gather_qmm", "gather_t", 2048, 2048, dtype="uint32",
                     params={"mode": "affine", "M": _m},
                     note=f"gather_qmm transpose=True, M = {_m} (affine_gather_qmm_t / gather_qmv)"))
PROBES.append(_p("gather_qmm_sorted", "gather_qmm", "gather_t", 2048, 2048, dtype="uint32",
                 params={"mode": "affine", "M": 1, "sorted": True, "T": 32},
                 note="gather_qmm with sorted rhs indices (gather_qmm_rhs: 64-bit y_col)"))

PROBE_BY_NAME = {p.name: p for p in PROBES}
QROWS_EXTRA = 63           # transpose=True: target row = first row past 2^31 bytes + 63
K_Q = 4096                 # quantized transpose=True: in features (2048 bytes per 4-bit row)
K_QN = 32                  # quantized transpose=False: in features (one BK tile)


def select(pattern: str = "", probes=None) -> list:
    """Probes (default: PROBES) whose name matches one of the comma-separated globs or whose
    family is named; 'large-stride' selects all."""
    probes = PROBES if probes is None else probes
    pats = [x for x in pattern.split(",") if x]
    if not pats:
        return list(probes)
    return [p for p in probes if any(fnmatch.fnmatchcase(p.name, q) or p.op == q or q in ("large_stride", "large-stride")
                                     for q in pats)]


# ----------------------------------------------------------------------------- geometry (no GPU)

@dataclass
class View:
    shape: tuple
    strides: tuple            # element strides in the buffer (functions of L)
    values: np.ndarray        # intended logical values (shape)


@dataclass
class Geom:
    probe: str
    mode: str                 # trigger | control | same
    L: int
    dtype: str
    view: View = None
    offset: int = 0           # element offset of the view in the buffer
    nelem: int = 0            # buffer elements
    entries: list = field(default_factory=list)    # [(flat offset, 1-D values)] written into the buffer
    landing: list = field(default_factory=list)    # flat offsets the wrapped elements read (in the buffer)
    wrapping: int = 0         # view elements whose row offset exceeds the limit
    max_row_offset: int = 0
    nbytes: int = 0           # estimated peak device memory of the run
    extra: dict = field(default_factory=dict)


def _view_layout(p: Probe, L: int):
    """(shape, strides, values, extra bytes) of the strided operand of a non-quantized probe."""
    k, op = p.kind, p.op
    i2 = lambda s: np.indices(s)
    if op == "matmul":
        if k in ("gemv_a", "gemv_vat", "gemv_tail"):
            kv = 8 if k == "gemv_tail" else 64
            v = np.repeat(np.arange(1, 5, dtype=np.float64)[:, None], kv, 1)      # row i = i + 1
            return (4, kv), (L, 1), v, 0
        if k == "gemv_t":
            i, j = i2((4, 64))
            return (4, 64), (L, 1), ((i + j) % 3 + 1).astype(np.float64), 0
        shapes = {"steel_a": (32, 64), "steel_b": (16, 64), "steel_ta": (16, 64), "steel_tb": (32, 16),
                  "steel_b_step": (17, 64), "steel_ta_step": (17, 64)}
        s = shapes[k]
        i, j = i2(s)
        return s, (L, 1), ((2 * i + j) % 3 + 1).astype(np.float64), 0
    if op == "addmm":
        if k == "steel_c":
            i, j = i2((49, 64))
            return (49, 64), (L, 1), (i % 5 + 1).astype(np.float64), 0
        if k == "gemv_t":
            return (1, 64), (64 * L, L), (np.arange(64) % 3 + 1).astype(np.float64)[None], 0
        if k == "gemv_wide":
            i, j = i2((2, 64))
            return (2, 64), (1, L), ((i + j) % 3 + 1).astype(np.float64), 0
        if k == "gemv_n1":
            # the size-1 column gets stride L too: (L, 1) fails at any L for an unrelated reason,
            # which would hide the overflow
            return (64, 1), (L, L), (np.arange(64) % 3 + 1).astype(np.float64)[:, None], 0
    if op == "bmm":
        if k == "out":
            m = np.ones((32, 4), bool)
            m[5, 2] = False
            return (32, 4), (L, 1), m, 0
        if k in ("lhs", "gemv_out", "rhs_step"):
            m = np.ones((32, 1), bool)
            m[3, 0] = False
            return (32, 1), (L, 1), m, 0
        if k == "lhs_step":
            m = np.ones((1, 32), bool)
            m[0, 3] = False
            return (1, 32), (32 * L, L), m, 0
        if k == "operand_a":
            i, j = i2((32, 64))
            return (32, 64), (L, 1), ((i + j) % 3 + 1).astype(np.float64), 0
        if k == "gemv_a":
            v = np.repeat(np.arange(1, 5, dtype=np.float64)[:, None], 64, 1)
            return (4, 64), (L, 1), v, 0
    if op == "sdpa":
        d = 64
        if k in ("vec_v_step", "full_v_step", "vec_k_step"):
            n = 33
        else:
            n = 32
        if k in ("vec_v_step", "full_v", "full_v_step"):
            v = np.zeros((1, 1, n, d))
            v[0, 0, n - 1] = 2.0                                   # the visible key n-1 carries 2
            return (1, 1, n, d), (n * L, n * L, L, 1), v, 0
        if k in ("vec_k_step", "full_k"):
            v = np.zeros((1, 1, n, d))
            v[0, 0, 2:, 0] = -64.0                                 # keys >= 2 hidden by the score
            return (1, 1, n, d), (n * L, n * L, L, 1), v, 0
        if k == "full_q":
            v = np.zeros((1, 1, 32, d))
            v[0, 0, :, 0] = 8.0
            return (1, 1, 32, d), (32 * L, 32 * L, L, 1), v, 0
        if k in ("vec_mask_kv", "vec_mask_kv_step"):
            kl = 32 if k == "vec_mask_kv" else 33
            m = np.zeros((1, 1, 1, kl), bool)
            m[..., 0] = m[..., kl - 1] = True
            return (1, 1, 1, kl), (kl * L, kl * L, kl * L, L), m, 0
        if k in ("vec_mask_q", "vec2pass_mask_q"):
            kl = 8 if k == "vec_mask_q" else 1024
            m = np.zeros((1, 1, 8, kl), bool)
            m[..., :2] = True
            return (1, 1, 8, kl), (8 * L, 8 * L, L, 1), m, 0
        if k == "vec_mask_head":
            m = np.zeros((1, 32, 1, 8), bool)
            m[..., :2] = True
            return (1, 32, 1, 8), (32 * L, L, 8, 1), m, 0
        if k == "full_mask_q":
            m = np.zeros((1, 1, 32, 32), bool)
            m[..., :2] = True
            return (1, 1, 32, 32), (32 * L, 32 * L, L, 1), m, 0
    if op == "compile":
        if k == "c2d":
            i, j = i2((64, 8))
            return (64, 8), (L, 1), (1 + (i + j) % 3).astype(np.float64), 0
        if k == "c3d":
            a, b, c = i2((2, 32, 8))
            return (2, 32, 8), (32 * L, L, 1), (1 + (a + b + c) % 3).astype(np.float64), 0
    if op == "sort":
        if k == "axis_stride":
            v = np.array([[9, 1] * 4, [1, 9] * 4], np.float64)
            return (2, 8), (L, 1), v, 0
        if k == "single":
            i, j = i2((64, 8))
            return (64, 8), (L, 1), (1 + (i * 37 + j * 11) % 64).astype(np.float64), 0
        if k == "multi":
            i, j = i2((4096, 8))
            return (4096, 8), (L, 1), (1 + (i * 7 + j) % 250).astype(np.float64), 0
    raise KeyError(f"no layout for {p.name}")


def _rel_offsets(shape, strides):
    """Element offsets of the view (relative to its start) and their 'row' parts (the sum over
    the non-unit strides: the part a kernel multiplies in 32 bits)."""
    idx = np.indices(shape).reshape(len(shape), -1).astype(np.int64)
    st = np.array(strides, np.int64)[:, None]
    rel = (idx * st).sum(0)
    row = (idx * st * (st != 1)).sum(0)
    return rel, row


def _entries_for(flat: np.ndarray, vals: np.ndarray) -> list:
    """Group (flat offset, value) pairs into runs of consecutive offsets."""
    order = np.argsort(flat, kind="stable")
    flat, vals = flat[order], vals[order]
    out = []
    start = 0
    for i in range(1, len(flat) + 1):
        if i == len(flat) or flat[i] != flat[i - 1] + 1:
            out.append((int(flat[start]), vals[start:i].copy()))
            start = i
    return out


def geometry(p: Probe, mode: str, layout=None, L: int = None) -> Geom:
    """Layout of one run (no MLX needed): stride, buffer size, entries, landing offsets.
    `layout(p, L)` gives (shape, strides, values, extra bytes) of the strided operand (default: the
    MLX probes' `_view_layout`); `L` overrides the stride of `p.pair()` (other libraries' probes,
    airlean/fuzz/large_stride_torch.py)."""
    if mode not in ("trigger", "control", "same"):
        raise ValueError(mode)
    lt, lc = p.pair()
    if L is None:
        L = lc if mode == "control" else lt
    g = Geom(p.name, mode, L, p.dtype)
    if layout is None and p.op in ("qmm", "gather_qmm"):
        return _qgeometry(p, mode, g)
    shape, strides, vals, extra = (layout or _view_layout)(p, L)
    rel, row = _rel_offsets(shape, strides)
    flat_vals = vals.reshape(-1)
    wraps = row > p.limit
    g.wrapping = int(wraps.sum())
    g.max_row_offset = int(row.max())
    off = 0
    if p.landing and mode != "control" and g.wrapping:
        if p.limit == I32:     # wrapped = exact - 2^32 < 0: shift the view so that it lands at >= 0
            off = TWO32 - int(row[wraps].min())
        land = off + rel[wraps] - TWO32
        g.landing = sorted(int(x) for x in land)
    g.view = View(tuple(shape), tuple(strides), vals)
    g.offset = off
    g.nelem = off + int(rel.max()) + 1
    flat = off + rel
    nz = flat_vals != 0
    g.entries = _entries_for(flat[nz], flat_vals[nz])
    if mode == "same" and g.landing:
        g.entries += _entries_for(np.array(g.landing, np.int64), flat_vals[wraps][np.argsort(rel[wraps])])
    g.nbytes = _round_up(g.nelem, BUF_W) * ESIZE[p.dtype] + extra + (64 << 20)
    return g


def _round_up(n, m):
    return -(-n // m) * m


def _qgeometry(p: Probe, mode: str, g: Geom) -> Geom:
    q = dict(p.params)
    if p.kind in ("qmm_t", "gather_t"):
        # rows of K_Q 4-bit weights (2048 bytes); target row: the first row whose byte offset is
        # past 2^31 (+ QROWS_EXTRA); control: the last row below 2^31 bytes
        rb = K_Q // 2
        if mode == "control":
            target = g.L
        else:
            target = g.L + QROWS_EXTRA
        n = target + 1
        front = 0
        if p.landing and mode != "control":
            # the view starts 2 GiB into the buffer; the wrapped offset of the target row
            # (target * rb - 2^32 bytes) then reads buffer row front + target - 2^32 / rb
            front = 1 << 20
            g.landing = [front + target - TWO32 // rb]
        g.extra = {"N": n, "K": K_Q, "target_row": target, "target_byte": target * rb,
                   "front_rows": front, "row_bytes": rb}
        g.nelem = (front + n) * (K_Q // 8)
        gs = 64 if q["mode"] == "affine" else 32
        sb = 2 if q["mode"] == "affine" else 1
        nsc = (2 if q["mode"] == "affine" else 1) * n * (K_Q // gs) * sb
        m = q.get("M", 1) * q.get("batch", 1) * q.get("T", 1)
        g.nbytes = g.nelem * 4 + nsc + m * n * 2 + (64 << 20)
        g.max_row_offset = target * rb
        g.wrapping = int(target * rb > p.limit)
        return g
    # qmm_n: w (K, N) quantized along N, rows of N * bits / 8 bytes; the loader computes
    # bi * N * bytes_per_pack (rows bi < BK = 32) and the K step BK * N * bytes_per_pack in int
    n, k, bits = g.L, q.get("K", K_QN), q.get("bits", 4)
    rb = n * bits // 8
    g.extra = {"N": n, "K": k, "bits": bits, "row_bytes": rb, "loader_product": p.mult * n, "front_rows": 0}
    if p.landing and mode != "control":
        # wrapped byte offset of row `mult`: (mult * N - 2^32) * bits / 8 (the product wraps before
        # the division by the pack factor); scales: (mult * N - 2^32) / group_size elements
        wb = (p.mult * n - TWO32) * bits // 8
        front = -(-(-wb) // rb)  # noqa: B002 (ceil division)
        gs = 64 if q["mode"] == "affine" else 32
        g.extra.update(front_rows=front, landing_byte=front * rb + wb,
                       landing_scale=front * (n // gs) + (p.mult * n - TWO32) // gs)
        g.landing = [front * rb + wb]
    rows = g.extra["front_rows"] + k
    g.nelem = rows * rb // 4
    gs = 64 if q["mode"] == "affine" else 32
    nsc = rows * (n // gs) * (4 if q["mode"] == "affine" else 1)
    m = q.get("M", 1)
    g.nbytes = g.nelem * 4 + nsc + m * n * 2 + 2 * n + (64 << 20)
    g.max_row_offset = p.mult * n
    g.wrapping = int(p.mult * n > p.limit)
    return g


def simulate(g: Geom) -> np.ndarray:
    """The logical view as it will be read from the buffer (entries outside the landing area);
    used as the input of the float64 reference."""
    vals = {}
    land = set(g.landing)
    for off, v in g.entries:
        for i, x in enumerate(v):
            if off + i not in land:
                vals[off + i] = x
    rel, _ = _rel_offsets(g.view.shape, g.view.strides)
    out = np.array([vals.get(g.offset + int(r), 0) for r in rel], np.float64)
    return out.reshape(g.view.shape)


# ----------------------------------------------------------------------------- execution (MLX)

def _dt(mx, name):
    return {"bfloat16": mx.bfloat16, "float16": mx.float16, "uint8": mx.uint8, "bool": mx.bool_,
            "uint32": mx.uint32}[name]


def build_buffer(mx, g: Geom):
    """The (rows, BUF_W) buffer: zeros plus the entries (lazy slice updates, so the zeros are
    donated and the peak stays at one buffer)."""
    dt = _dt(mx, g.dtype)
    rows = _round_up(g.nelem, BUF_W) // BUF_W
    buf = mx.zeros((rows, BUF_W), dt)
    for off, v in g.entries:
        i = 0
        while i < len(v):
            r, c = divmod(off + i, BUF_W)
            n = min(len(v) - i, BUF_W - c)
            buf[r, c:c + n] = mx.array(np.asarray(v[i:i + n]), dtype=dt) if g.dtype != "bool" \
                else mx.array(np.asarray(v[i:i + n], bool))
            i += n
    mx.eval(buf)
    return buf


def _f(mx, a):
    return np.array(a.astype(mx.float32)).astype(np.float64)


def _cmp(got, exp):
    got, exp = np.asarray(got, np.float64), np.asarray(exp, np.float64)
    if got.shape != exp.shape:
        return False, -1, [f"shape {got.shape} != {exp.shape}"]
    bad = np.argwhere(~(got == exp))
    where = [tuple(int(x) for x in b) for b in bad[:6]]
    return len(bad) == 0, int(len(bad)), [{"at": w, "got": float(got[w]), "exp": float(exp[w])} for w in where]


def _mm(a, b):
    """Exact product of small-integer matrices (int64, no BLAS)."""
    return (np.asarray(a).astype(np.int64) @ np.asarray(b).astype(np.int64)).astype(np.float64)


def _ops_strided(mx, p: Probe, x):
    """(function of the strided operand -> output arrays, reference from the logical view).
    The function is called with the view (GPU), with a contiguous copy (GPU) and on the CPU."""
    k, op = p.kind, p.op
    f16, bf16 = mx.float16, mx.bfloat16
    if op == "matmul":
        dt = bf16
        if k in ("gemv_a", "gemv_tail"):
            kv = x.shape[1]
            return (lambda a: [a @ mx.ones((kv,), dt)]), (lambda v: [_mm(v, np.ones(kv))])
        if k == "gemv_vat":
            return (lambda a: [mx.ones((64,), dt) @ a.T]), (lambda v: [_mm(np.ones(64), v.T)])
        if k == "gemv_t":
            return (lambda a: [mx.ones((4,), dt) @ a]), (lambda v: [_mm(np.ones(4), v)])
        if k == "steel_a":
            return (lambda a: [a @ mx.ones((64, 64), dt)]), (lambda v: [_mm(v, np.ones((64, 64)))])
        if k == "steel_b":
            return (lambda b: [mx.ones((32, 16), dt) @ b]), (lambda v: [_mm(np.ones((32, 16)), v)])
        if k == "steel_ta":
            return (lambda s: [s.T @ mx.ones((16, 64), dt)]), (lambda v: [_mm(v.T, np.ones((16, 64)))])
        if k == "steel_tb":
            return (lambda s: [mx.ones((32, 16), dt) @ s.T]), (lambda v: [_mm(np.ones((32, 16)), v.T)])
        if k == "steel_b_step":
            return (lambda b: [mx.ones((32, 17), dt) @ b]), (lambda v: [_mm(np.ones((32, 17)), v)])
        if k == "steel_ta_step":
            return (lambda s: [s.T @ mx.ones((17, 64), dt)]), (lambda v: [_mm(v.T, np.ones((17, 64)))])
    if op == "addmm":
        if k == "steel_c":
            return (lambda c: [mx.addmm(c, mx.ones((49, 16), bf16), mx.ones((16, 64), bf16))]), \
                   (lambda v: [v + 16])
        if k == "gemv_t":
            return (lambda c: [mx.addmm(c, mx.ones((1, 32), f16), mx.ones((32, 64), f16))]), (lambda v: [v + 32])
        if k == "gemv_wide":
            return (lambda c: [mx.addmm(c, mx.ones((2, 32), f16), mx.ones((64, 32), f16).T)]), (lambda v: [v + 32])
        if k == "gemv_n1":
            return (lambda c: [mx.addmm(c, mx.ones((64, 32), f16), mx.ones((32, 1), f16))]), (lambda v: [v + 32])
    if op == "bmm":
        bs = 32
        kron = lambda m: np.kron(m.astype(np.float64), np.ones((bs, bs)))
        if k == "out":
            return (lambda m: [mx.block_masked_mm(mx.ones((1024, 32), f16), mx.ones((32, 128), f16), bs, mask_out=m)]), \
                   (lambda m: [32.0 * kron(m)])
        if k == "gemv_out":
            return (lambda m: [mx.block_masked_mm(mx.ones((1024, 32), f16), mx.ones((32, 1), f16), bs, mask_out=m)]), \
                   (lambda m: [32.0 * np.repeat(m.astype(np.float64), bs, 0)])
        if k == "lhs":
            return (lambda m: [mx.block_masked_mm(mx.ones((1024, 32), f16), mx.ones((32, 128), f16), bs,
                                                  mask_lhs=m, mask_rhs=mx.ones((1, 4), mx.bool_))]), \
                   (lambda m: [32.0 * np.repeat(m.astype(np.float64), bs, 0) * np.ones((1, 128))])
        if k == "lhs_step":
            return (lambda m: [mx.block_masked_mm(mx.ones((32, 1024), f16), mx.ones((1024, 32), f16), bs,
                                                  mask_lhs=m, mask_rhs=mx.ones((32, 1), mx.bool_))]), \
                   (lambda m: [np.full((32, 32), 32.0 * m.sum())])
        if k == "rhs_step":
            return (lambda m: [mx.block_masked_mm(mx.ones((32, 1024), f16), mx.ones((1024, 32), f16), bs,
                                                  mask_lhs=mx.ones((1, 32), mx.bool_), mask_rhs=m)]), \
                   (lambda m: [np.full((32, 32), 32.0 * m.sum())])
        if k == "operand_a":
            return (lambda a: [mx.block_masked_mm(a, mx.ones((64, 64), f16), bs, mask_out=mx.ones((1, 2), mx.bool_))]), \
                   (lambda v: [_mm(v, np.ones((64, 64)))])
        if k == "gemv_a":
            return (lambda a: [mx.block_masked_mm(a, mx.ones((64, 1), f16), bs, mask_out=mx.ones((1, 1), mx.bool_))]), \
                   (lambda v: [_mm(v, np.ones((64, 1)))])
    if op == "sdpa":
        # exact designs: two visible keys with weight 1/2 each (score 0; hidden keys score
        # 8 * -64 = -512 or a False mask), V of the visible keys 0 and 2: output exactly 1
        sd = mx.fast.scaled_dot_product_attention
        d = 64

        def q_k(n_q, n_k, visible=None, q8=True, heads=1):
            q = np.zeros((1, heads, n_q, d), np.float16)
            if q8:
                q[..., 0] = 8
            kk = np.zeros((1, heads, n_k, d), np.float16)
            if visible is not None:
                kk[..., 0] = -64
                kk[..., list(visible), 0] = 0
            return mx.array(q), mx.array(kk)

        def v_of(n_k, visible=(0, 1), heads=1):
            v = np.full((1, heads, n_k, d), 4, np.float16)
            v[..., visible[0], :] = 0
            v[..., visible[1], :] = 2
            return mx.array(v)
        one = lambda n_q, heads=1: [np.ones((1, heads, n_q, d))]
        nq = 1 if k.startswith("vec") else 32
        if k in ("vec_v_step", "full_v", "full_v_step"):
            n = x.shape[2]
            q, kk = q_k(nq, n, visible=(0, n - 1))
            return (lambda v: [sd(q, kk, v, scale=1.0)]), (lambda v: one(nq))
        if k in ("vec_k_step", "full_k"):
            n = x.shape[2]
            q, _ = q_k(nq, n)
            v = v_of(n)
            return (lambda kk: [sd(q, kk, v, scale=1.0)]), (lambda kk: one(nq))
        if k == "full_q":
            _, kk = q_k(32, 32, visible=(0, 1))
            v = v_of(32)
            return (lambda q: [sd(q, kk, v, scale=1.0)]), (lambda q: one(32))
        if k in ("vec_mask_kv", "vec_mask_kv_step"):
            n = x.shape[3]
            q, kk = q_k(1, n, q8=False)
            v = v_of(n, visible=(0, n - 1))
            return (lambda m: [sd(q, kk, v, scale=1.0, mask=m)]), (lambda m: one(1))
        if k in ("vec_mask_q", "vec2pass_mask_q", "full_mask_q"):
            n_q, n = x.shape[2], x.shape[3]
            q, kk = q_k(n_q, n, q8=False)
            v = v_of(n)
            return (lambda m: [sd(q, kk, v, scale=1.0, mask=m)]), (lambda m: one(n_q))
        if k == "vec_mask_head":
            q, kk = q_k(1, 8, q8=False, heads=32)
            v = v_of(8, heads=32)
            return (lambda m: [sd(q, kk, v, scale=1.0, mask=m)]), (lambda m: one(1, 32))
    if op == "compile":
        if k == "c2d":
            f = mx.compile(lambda t: (t + 1) * 2)
            return (lambda t: [f(t)]), (lambda v: [(v + 1) * 2])
        if k == "c3d":
            bnp = (np.indices((2, 32, 8))[1] % 2).astype(np.uint8)
            b = mx.array(bnp)
            f = mx.compile(lambda a, c: a * 3 + c)
            return (lambda t: [f(t, b)]), (lambda v: [v * 3 + bnp])
    if op == "sort":
        if k == "multi":
            return (lambda t: [mx.sort(t, axis=0)]), (lambda v: [np.sort(v, axis=0)])
        return (lambda t: [mx.sort(t, axis=0), mx.argsort(t, axis=0)]), \
               (lambda v: [np.sort(v, axis=0), np.argsort(v, axis=0, kind="stable")])
    raise KeyError(p.name)


def _np_out(mx, ys):
    return [_f(mx, y) for y in ys]


def run_strided(mx, p: Probe, g: Geom) -> dict:
    buf = build_buffer(mx, g)
    x = mx.as_strided(buf, g.view.shape, g.view.strides, g.offset)
    logical = simulate(g)
    fn, ref = _ops_strided(mx, p, x)
    exp = ref(logical)
    gpu = _np_out(mx, fn(x))
    res = {}
    oks, wrong, where = [], 0, []
    for i, (a, e) in enumerate(zip(gpu, exp)):
        ok, nb, w = _cmp(a, e)
        oks.append(ok)
        wrong += max(nb, 0)
        where += [dict(out=i, **d) if isinstance(d, dict) else d for d in w]
    res["gpu_ok"] = all(oks)
    res["wrong"] = wrong
    res["where"] = where[:6]
    res["wrong_positions"] = _positions(gpu, exp)
    copy = mx.contiguous(x)
    mx.eval(copy)
    res["copy_ok"] = all(_cmp(a, e)[0] for a, e in zip(_np_out(mx, fn(copy)), exp))
    try:
        with mx.stream(mx.cpu):
            cpu = _np_out(mx, fn(x))
        res["cpu_ok"] = all(_cmp(a, e)[0] for a, e in zip(cpu, exp))
    except Exception as e:  # noqa: BLE001  (an op without a CPU kernel)
        res["cpu_ok"] = None
        res["cpu_error"] = f"{type(e).__name__}: {str(e)[:160]}"
    res["view_check"] = bool(np.array_equal(logical, np.asarray(g.view.values, np.float64)))
    del x, copy, buf
    return res


def _positions(gpu, exp) -> list:
    out = []
    for i, (a, e) in enumerate(zip(gpu, exp)):
        if a.shape == e.shape:
            out += [[i] + [int(t) for t in b] for b in np.argwhere(~(a == e))[:64]]
    return out


def _qweights(mx, g: Geom, p: Probe):
    """transpose=True weights: zeros except the target row (and the landing row in `same`)."""
    q = dict(p.params)
    kw = K_Q // 8
    code = 0x11111111 if q["mode"] == "affine" else 0x22222222       # affine 1 / mxfp4 1.0
    e = g.extra
    rows = e["front_rows"] + e["N"]
    w = mx.zeros((rows, kw), mx.uint32)
    w[e["front_rows"] + e["target_row"]] = mx.full((kw,), code, mx.uint32)
    if g.mode == "same" and g.landing:
        w[g.landing[0]] = mx.full((kw,), code, mx.uint32)
    mx.eval(w)
    if e["front_rows"]:
        w = w[e["front_rows"]:]
    return w


def _qscales(mx, q, n, k):
    if q["mode"] == "affine":
        return mx.ones((n, k // 64), mx.float16), mx.zeros((n, k // 64), mx.float16), 64
    return mx.full((n, k // 32), 127, mx.uint8), None, 32


def run_qmm_t(mx, p: Probe, g: Geom) -> dict:
    q = dict(p.params)
    e = g.extra
    n, k, t = e["N"], e["K"], e["target_row"]
    w = _qweights(mx, g, p)
    sc, bi, gs = _qscales(mx, q, n, k)
    mx.eval(sc, *([bi] if bi is not None else []))
    m = q.get("M", 1)
    if p.kind == "gather_t":
        w3, sc3 = w[None], sc[None]
        bi3 = bi[None] if bi is not None else None
        if q.get("sorted"):
            nt = q.get("T", 32)
            x = mx.ones((nt, 1, k), mx.float16)
            ridx = mx.zeros((nt,), mx.uint32)

            def fn(ww, ss, bb):
                return mx.gather_qmm(x, ww, ss, bb, rhs_indices=ridx, transpose=True, group_size=gs, bits=4,
                                     mode=q["mode"], sorted_indices=True)
        else:
            x = mx.ones((1, m, k), mx.float16)
            idx = mx.array([0], mx.uint32)

            def fn(ww, ss, bb):
                return mx.gather_qmm(x, ww, ss, bb, lhs_indices=idx, rhs_indices=idx, transpose=True,
                                     group_size=gs, bits=4, mode=q["mode"])
        args = (w3, sc3, bi3)
        small = (lambda: (mx.contiguous(w3[:, t:t + 1]), mx.contiguous(sc3[:, t:t + 1]),
                          mx.contiguous(bi3[:, t:t + 1]) if bi3 is not None else None))
    else:
        x = mx.ones((q["batch"], m, k) if q.get("batch") else (m, k), mx.float16)

        def fn(ww, ss, bb):
            return mx.quantized_matmul(x, ww, ss, bb, transpose=True, group_size=gs, bits=4, mode=q["mode"])
        args = (w, sc, bi)
        small = (lambda: (mx.contiguous(w[t:t + 1]), mx.contiguous(sc[t:t + 1]),
                          mx.contiguous(bi[t:t + 1]) if bi is not None else None))
    y = fn(*args)
    mx.eval(y)
    yn = np.array(y.astype(mx.float32)).reshape(-1, n)
    exp = np.zeros_like(yn)
    exp[:, t] = k
    ok, nb, where = _cmp(yn, exp)
    res = {"gpu_ok": ok, "wrong": nb, "where": where,
           "wrong_positions": [[0] + [int(v) for v in b] for b in np.argwhere(yn != exp)[:64]],
           "target_values": sorted(set(yn[:, t].tolist()))[:4]}
    del y, yn
    ws, ss, bs = small()
    mx.eval(ws, ss, *([bs] if bs is not None else []))
    ys = np.array(fn(ws, ss, bs).astype(mx.float32)).reshape(-1)
    res["copy_ok"] = bool((ys == k).all())
    with mx.stream(mx.cpu):
        yc = np.array(fn(ws, ss, bs).astype(mx.float32)).reshape(-1)
    res["cpu_ok"] = bool((yc == k).all())
    res["note"] = "copy/cpu: the target weight row as a small contiguous array"
    return res


def _fill_flat(buf, start: int, length: int, value):
    """Set `length` consecutive elements of a 2-D array starting at flat index `start`."""
    w = buf.shape[1]
    i = 0
    while i < length:
        r, c = divmod(start + i, w)
        n = min(length - i, w - c)
        buf[r, c:c + n] = value
        i += n
    return buf


def run_qmm_n(mx, p: Probe, g: Geom) -> dict:
    q = dict(p.params)
    e = g.extra
    n, k, bits, front = e["N"], e["K"], e["bits"], e["front_rows"]
    code = {(4, "affine"): 0x11111111, (8, "affine"): 0x01010101, (4, "mxfp4"): 0x22222222}[(bits, q["mode"])]
    kw = n * bits // 32
    if q["mode"] == "affine":
        gs, sdt = 64, mx.float16
        one = 1
    else:
        gs, sdt = 32, mx.uint8
        one = 127
    # front rows (landing layout) are 0 (flip); in `same` the bytes / scales that the wrapped
    # offsets of row `mult` read hold the right values
    w = mx.full((front + k, kw), code, mx.uint32)
    sc = mx.full((front + k, n // gs), one, sdt)
    if front:        # lazy slice updates: the full() buffers are donated, one copy at the peak
        w[:front] = mx.zeros((1, kw), mx.uint32)
        sc[:front] = mx.zeros((1, n // gs), sdt)
    if front and g.mode == "same":
        w = _fill_flat(w, e["landing_byte"] // 4, e["row_bytes"] // 4, code)
        sc = _fill_flat(sc, e["landing_scale"], n // gs, one)
    bi = mx.zeros((front + k, n // gs), mx.float16) if q["mode"] == "affine" else None
    mx.eval(w, sc, *([bi] if bi is not None else []))
    if front:
        w, sc = w[front:], sc[front:]
        bi = bi[front:] if bi is not None else None
    m = q["M"]
    x = mx.ones((m, k), mx.float16)
    fn = lambda ww, ss, bb: mx.quantized_matmul(x, ww, ss, bb, transpose=False, group_size=gs, bits=bits,
                                                mode=q["mode"])
    y = fn(w, sc, bi)
    mx.eval(y)
    nb, cols = 0, None
    for r0 in range(0, m, 4):
        bad = y[r0:r0 + 4] != k
        cnt = int(mx.sum(bad).item())
        if cnt:
            nb += cnt
            c = np.flatnonzero(np.array(mx.any(bad, axis=0)))
            cols = c if cols is None else np.union1d(cols, c)
        del bad
    res = {"gpu_ok": nb == 0, "wrong": nb,
           "where": [] if cols is None else [{"wrong_columns_first": [int(c) for c in cols[:6]],
                                                "wrong_columns": int(len(cols))}],
           "wrong_positions": [] if cols is None else [[0, int(c)] for c in cols[:64]]}
    if nb:
        res["sample"] = sorted(set(np.array(y[:, int(cols[0])].astype(mx.float32)).tolist()))[:4]
    del y
    c0 = (int(cols[0]) // 64 * 64) if cols is not None else n - 64
    per = 32 // bits
    ws = mx.contiguous(w[:, c0 // per:(c0 + 64) // per])
    ss = mx.contiguous(sc[:, c0 // gs:(c0 + 64) // gs])
    bs = mx.contiguous(bi[:, c0 // gs:(c0 + 64) // gs]) if bi is not None else None
    ys = np.array(fn(ws, ss, bs).astype(mx.float32))
    res["copy_ok"] = bool((ys == k).all())
    with mx.stream(mx.cpu):
        yc = np.array(fn(ws, ss, bs).astype(mx.float32))
    res["cpu_ok"] = bool((yc == k).all())
    res["note"] = f"copy/cpu: weight columns {c0}..{c0 + 63} as a small contiguous array"
    return res


def run_one(name: str, mode: str) -> dict:
    """One run of one probe in this process (needs MLX)."""
    import mlx.core as mx
    p = PROBE_BY_NAME[name]
    g = geometry(p, mode)
    t0 = time.time()
    mx.set_default_device(mx.gpu)
    mx.reset_peak_memory()
    base = {"probe": name, "mode": mode, "L": g.L, "mult": p.mult, "limit": p.limit,
            "max_row_offset": g.max_row_offset, "over_limit": g.max_row_offset > p.limit,
            "landing": g.landing[:4], "buffer_gib": round(g.nelem * ESIZE[p.dtype] / 2 ** 30, 3),
            "version": mx.__version__}
    try:
        if p.op in ("qmm", "gather_qmm"):
            r = run_qmm_t(mx, p, g) if p.kind in ("qmm_t", "gather_t") else run_qmm_n(mx, p, g)
        else:
            r = run_strided(mx, p, g)
    except Exception as e:  # noqa: BLE001
        r = {"error": f"{type(e).__name__}: {str(e)[:300]}"}
    base.update(r)
    base["peak_gib"] = round(mx.get_peak_memory() / 2 ** 30, 3)
    base["seconds"] = round(time.time() - t0, 1)
    return base


# ----------------------------------------------------------------------------- orchestration

def run_isolated(python: str, name: str, mode: str, *, timeout: float = 900, log=None,
                 module: str = "airlean.fuzz.large_stride") -> dict:
    """One run in a fresh process (`python -m module --run name mode`, driver.result_child)."""
    r, rc, tail = result_child([python, "-m", module, "--run", name, mode], timeout=timeout)
    if r is None:
        return {"probe": name, "mode": mode, "error": "timeout" if rc == "timeout" else f"process rc={rc}: {tail[-400:]}"}
    if log:
        log(f"  {name} {mode}: L={r.get('L')} gpu_ok={r.get('gpu_ok')} cpu_ok={r.get('cpu_ok')} "
            f"copy_ok={r.get('copy_ok')} wrong={r.get('wrong')} peak={r.get('peak_gib')}GiB "
            f"{r.get('seconds')}s {r.get('error', '')}")
    return r


def label(p: Probe, version: str = "", lib: str = "mlx") -> str:
    """KnownBug id explaining a finding of this probe (airlean.fuzz.triage signatures), or ''."""
    from airlean.fuzz.triage import known_bug
    kb = known_bug(lib, "ls_" + p.op, p, None, version or None)
    return kb.id if kb else ""


def _past_limit(run: dict):
    """Whether a run's largest row offset is past its limit (None: the run does not say)."""
    m, lim = run.get("max_row_offset"), run.get("limit")
    return m > lim if type(m) is int and type(lim) is int else None


def check_probe(p: Probe, python: str, *, max_gb: float = 4.5, timeout: float = 900,
                log=None, lib: str = "mlx", module: str = "airlean.fuzz.large_stride", geom=None) -> dict:
    """Tier one probe (see the module docstring). Returns a finding-like dict. `lib`, `module` and
    `geom` (the geometry function) select another library's probes (large_stride_torch.py)."""
    geom = geom or geometry
    gt = geom(p, "trigger")
    out = {"probe": p.name, "op": p.op, "kind": p.kind, "note": p.note, "lib": lib,
           "stride_trigger": gt.L, "stride_control": geom(p, "control").L, "gib": round(gt.nbytes / 2 ** 30, 2),
           "runs": []}
    if gt.nbytes > max_gb * 2 ** 30:
        out.update(tier="skipped", reason=f"needs ~{gt.nbytes / 2 ** 30:.1f} GB > {max_gb} GB")
        return out

    def run(mode):
        return run_isolated(python, p.name, mode, module=module, timeout=timeout, log=log)
    t1 = run("trigger")
    out["runs"].append(t1)
    out["version"] = t1.get("version", "")
    if "error" in t1:
        out.update(tier="error", reason=t1["error"])
        return out
    if t1.get("gpu_ok"):
        out.update(tier="pass", reason="trigger exact")
        return out
    c, t2 = run("control"), run("trigger")
    out["runs"] += [c, t2]
    s = None
    if gt.landing:
        s = run("same")
        out["runs"].append(s)
    why = []
    if t1.get("gpu_ok") is not False:
        why.append("the trigger run reported no result")
    if _past_limit(t1) is not True or _past_limit(c) is not False:
        why.append("the trigger and control runs do not straddle the limit")
    if c.get("gpu_ok") is not True:
        why.append("control not exact" if "error" not in c else f"control error: {c['error'][:80]}")
    if not (t1.get("cpu_ok") is True or t1.get("copy_ok") is True):
        why.append("neither the CPU stream nor a contiguous copy is exact")
    if t2.get("gpu_ok") is not False:
        why.append("not wrong again in a fresh process")
    elif t2.get("wrong_positions") != t1.get("wrong_positions"):
        why.append("wrong at other positions in the fresh process")
    if s is not None and s.get("gpu_ok") is not True:
        why.append("landing 'same' run not exact")
    tier = "CONFIRMED" if not why else "SUSPECT"
    reason = "; ".join(why) if why else (
        f"wrong past the limit ({gt.max_row_offset} > {p.limit}), control L={c.get('L')} exact, "
        f"{'CPU' if t1.get('cpu_ok') else 'contiguous copy'} exact, reproduced in a fresh process"
        + (", landing flip/same proof" if s is not None else ""))
    out.update(tier=tier, reason=reason, known=label(p, out["version"], lib) if tier == "CONFIRMED" else "",
               wrong=t1.get("wrong"), where=t1.get("where"))
    from airlean.engine import findings as FD
    from airlean.lean import seal
    with seal.ensure_session() as (seal_log, _owned):
        observed.check(out, "large-stride", {"trigger": t1, "control": c, "again": t2, "same": s,
                                             "landing": bool(gt.landing)})
        FD.cap_untested_dict(out, source="large-stride")
        seal.verify_dict_records([out], seal_log, source="large-stride",
                                 kind_fn=lambda _r: "large-stride")
    return out


def run_family(python: str, pattern: str = "", *, max_gb: float = 4.5, out: str = "",
               log=None, probes=None, check=None, name: str = "large-stride") -> list:
    """check_probe (or `check`) on every selected probe (of `probes`, default PROBES); the results,
    each also appended to `out` as a JSON line."""
    log = log or (lambda m: print(m, flush=True))
    check = check or check_probe
    res = []
    for p in select(pattern, probes):
        log(f"[{name}] {p.name}: {p.note}")
        f = check(p, python, max_gb=max_gb, log=log)
        log(f"[{name}] {p.name}: {f['tier']}" + (f" known={f.get('known') or '-'}" if f["tier"] in
                                                  ("CONFIRMED", "SUSPECT") else "") + f" ({f.get('reason', '')})")
        res.append(f)
        if out:
            with open(out, "a") as fh:
                fh.write(json.dumps(f, default=str) + "\n")
    return res


def summary_lines(res: list) -> list:
    lines = ["| probe | tier | known | stride (trigger / control) | wrong | reason |", "|---|---|---|---|---|---|"]
    for f in res:
        lines.append(f"| {f['probe']} | {f['tier']} | {f.get('known') or ''} | {f.get('stride_trigger')} / "
                     f"{f.get('stride_control')} | {f.get('wrong', '')} | {f.get('reason', '')[:120]} |")
    return lines


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="large-stride 32-bit index-overflow probes (MLX)")
    ap.add_argument("--run", nargs=2, metavar=("PROBE", "MODE"), help="one run in this process")
    ap.add_argument("--python", default=sys.executable, help="interpreter with the MLX under test")
    ap.add_argument("--probes", default="", help="comma-separated probe names / families / globs")
    ap.add_argument("--max-gb", type=float, default=4.5)
    ap.add_argument("--max-load", type=float, help=loadwait.HELP)
    ap.add_argument("--out", default="", help="append findings (JSON lines) here")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args(argv)
    if a.run:
        print("RESULT " + json.dumps(run_one(*a.run), default=str), flush=True)
        return 0
    if a.list:
        for p in select(a.probes):
            g = geometry(p, "trigger")
            print(f"{p.name:26s} {p.op:10s} L={g.L:<11d} ctl={p.pair()[1]:<11d} {g.nbytes / 2 ** 30:5.2f} GB "
                  f"{'landing ' if p.landing else ''}{p.note}")
        return 0
    loadwait.set_limit(a.max_load)
    res = run_family(a.python, a.probes, max_gb=a.max_gb, out=a.out)
    print("\n".join(summary_lines(res)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
