"""Large-stride family for PyTorch MPS: 32-bit index-overflow probes (see large_stride.py).

Same recipe and tiering as the MLX probes (`large_stride.check_probe`): a view (`as_strided`) of
a 2-4.4 GiB zero buffer whose row / sequence / head stride puts one exact element offset just past
INT32_MAX (`int` offsets) or UINT32_MAX (`uint` offsets), a control just below the limit, an exact
reference (small integers, 0/1 masks, attention designs with exact dyadic results), the CPU and a
contiguous copy of the view on the GPU, a fresh-process repeat and, when the wrapped address lands
inside the buffer, the flip/same landing proof.

PyTorch differs from MLX in two ways that shape the probes:
* the storage offset is always bound as a 64-bit buffer byte offset, so only in-kernel products
  of sizes and strides can wrap (relative to the first element of the view);
* most generic paths (TensorIterator kernels, reductions, pooling, gather/scatter, integer mm)
  are guarded by `canUse32BitIndexMath` / `can_use_32bit_indexing()` or index in 64 bits. Probes
  on such paths are the family's clean controls (`expect="clean"`).

Two probe kinds:
* strided: one operand is a view into a big buffer (geometry from large_stride.geometry with this
  module's layouts);
* rows: quantized int4 / int8 matmuls whose weight is a contiguous (N, K) matrix of 2-4 GiB; the
  kernel computes the row offset `n * K` in 32 bits. Trigger N puts some rows at n * K >= 2^32,
  control N keeps every row below; the wrapped rows read rows n - 2^32 / K, which the landing
  proof checks (flip: different values there; same: the right values there).

    python -m airlean.fuzz.large_stride_torch [--python PY] [--probes GLOB,..] [--max-gb 4.5]
                                              [--out findings.jsonl] [--list]
    python -m airlean.fuzz.large_stride_torch --run PROBE MODE      (one run in this process)

Also `airlean dev fuzz --lib torch --oracle large-stride [--ops FAMILY|PROBE,...]` and the bench path
`large_stride` for torch venvs.
"""
from __future__ import annotations

import argparse
import json
import sys
import time

import numpy as np

from airlean.engine import loadwait
from airlean.fuzz import large_stride as LS
from airlean.fuzz.large_stride import TWO32, U32, Geom, Probe

MODULE = "airlean.fuzz.large_stride_torch"
K_ROWS = 1 << 16            # rows probes: K (elements per weight row); 2^32 / K = 65536 rows


_p = LS._p


# Tile shapes (PyTorch 2.15.0 sources, aten/src/ATen/native/mps/kernels):
#   prefill attention (qL > 8, head dim 64): BlockLoaderT rows bi < BQ = BK = 32 (MPP: BQ 64,
#     BK 32), `bi * src_ld` with `int src_ld = int(K_strides[2])` (PrefillAttention.h:79/626-629);
#     the key-block step BK * src_ld (tile_stride) in int
#   decode attention (qL <= 8): sdpa_vector BN = 32 keys per step, mask offsets in uint
#     (DecodeAttention.h:43-46/74-75/141); sdpa_vector_2pass_1 (kL >= 1024) mask offsets summed
#     into a uint (:244-245)
#   _weight_int4pack_mm: `B + (n * K) / 2` in uint (Quantized.metal:112)
#   _weight_int8pack_mm: int8pack_mv `first_row * K` (uint, :566), large_m_int8pack_mm
#     `nbytes_B_row * row` (uint, :310)
PROBES = [
    # -- scaled_dot_product_attention, prefill kernels (qL = 32 > 8, head dim 64). float16 / bfloat16
    #    take prefill_attention_mpp when the device has Metal Performance Primitives (M4 / macOS 27:
    #    yes): 16-row MPP fragments with separate pointer additions (in-tile offsets stay < 16 * L),
    #    then `K += BK * k_seq_stride; V += BK * v_seq_stride` in int per key block (BK = 32)
    _p("sdpa_prefill_k", "sdpa", "prefill_k", 31, 64, dtype="float16",
       note="qL 32, K seq stride L, key row 31 of the 32-row K block (in-tile offsets)"),
    _p("sdpa_prefill_v", "sdpa", "prefill_v", 31, 64, dtype="float16",
       note="qL 32, V seq stride L, value row 31 of the 32-row V block (in-tile offsets)"),
    _p("sdpa_prefill_q", "sdpa", "prefill_q", 31, 64, dtype="float16",
       note="qL 32, Q seq stride L, query row 31 of the Q block (in-tile offsets)"),
    _p("sdpa_prefill_v_step", "sdpa", "prefill_v_step", 32, 64, dtype="float16",
       note="qL 32, kL 33, V seq stride L: the key-block step V += BK * v_seq_stride crosses"),
    _p("sdpa_prefill_k_step", "sdpa", "prefill_k_step", 32, 64, dtype="float16",
       note="qL 32, kL 33, K seq stride L: the key-block step K += BK * k_seq_stride crosses"),
    _p("sdpa_prefill_v_step_bf16", "sdpa", "prefill_v_step", 32, 64, dtype="bfloat16",
       note="bfloat16, qL 32, kL 33, V seq stride L: the key-block step crosses"),
    _p("sdpa_prefill_k_bf16", "sdpa", "prefill_k", 31, 64, dtype="bfloat16",
       note="bfloat16, qL 32, K seq stride L, key row 31 of the 32-row K block"),
    _p("sdpa_prefill_q_bf16", "sdpa", "prefill_q", 31, 64, dtype="bfloat16",
       note="bfloat16, qL 32, Q seq stride L, query row 31 of the Q block"),
    _p("sdpa_prefill_v_stride", "sdpa", "prefill_v_stride", 1, 64, dtype="float16",
       note="qL 32, kL 2, V seq stride itself >= 2^31 (int(V_strides[2]) narrows it)"),
    _p("sdpa_prefill_mask_q", "sdpa", "prefill_mask_q", 31, 32, dtype="float16",
       params={"expect": "clean"},
       note="qL 32, additive float16 mask, query stride L (mask offsets use int64 M_strides: control)"),
    # -- scaled_dot_product_attention, decode kernels (qL <= 8). A bool mask is converted to a dense
    #    additive mask first (attention.cpp convert_boolean_attn_mask: at::where), so these probes
    #    reach where() on the view, not the decode kernels' uint mask offsets (which need an
    #    8 GiB float16 mask view)
    _p("sdpa_vec_mask_kv", "sdpa", "vec_mask_kv", 31, 1, limit=U32, dtype="bool", landing=True,
       note="qL 1, kL 32 (sdpa_vector), bool mask key stride L, key 31"),
    _p("sdpa_vec_mask_kv_step", "sdpa", "vec_mask_kv_step", 32, 1, limit=U32, dtype="bool", landing=True,
       note="qL 1, kL 33 (sdpa_vector), bool mask key stride L, key 32: mask += BN * stride"),
    _p("sdpa_vec_mask_q", "sdpa", "vec_mask_q", 7, 8, limit=U32, dtype="bool", landing=True,
       note="qL 8, kL 8 (sdpa_vector), bool mask query stride L, query 7"),
    _p("sdpa_vec_mask_head", "sdpa", "vec_mask_head", 31, 8, limit=U32, dtype="bool", landing=True,
       note="32 heads, qL 1, kL 8 (sdpa_vector), bool mask head stride L, head 31"),
    _p("sdpa_vec2pass_mask_q", "sdpa", "vec2pass_mask_q", 7, 1024, limit=U32, dtype="bool", landing=True,
       note="qL 8, kL 1024 (sdpa_vector_2pass), bool mask query stride L, query 7"),
    # -- integer matmuls (int8 / uint8 views)
    _p("intmm_mpp_a", "intmm", "mpp_a", 63, 64, dtype="int8",
       note="torch._int_mm(int8 a, b), a (64, 64) rows L apart: int_mm_mpp (int32 tensor extents)"),
    _p("intmm_uchar_a", "intmm", "uchar_a", 63, 64, dtype="uint8", params={"expect": "clean"},
       note="torch._int_mm(uint8 a, b), a (64, 64) rows L apart: int_mm_uchar (ulong strides, control)"),
    _p("mm_int8_a", "intmm", "mm_a", 31, 64, dtype="int8", params={"expect": "clean"},
       note="torch.mm(int8 a, b), a (32, 64) rows L apart: matmul kernel (ulong strides, control)"),
    # -- generic paths with a 64-bit index or a host guard (controls)
    _p("gather_rows", "generic", "gather", 63, 8, dtype="uint8", params={"expect": "clean"},
       note="torch.gather(x, 1, idx), x (64, 8) rows L apart (long offsets, control)"),
    _p("sum_rows", "generic", "sum", 63, 8, dtype="uint8", params={"expect": "clean"},
       note="x.sum(1) and x.sum(), x (64, 8) rows L apart (canUse32BitIndexMath guard, control)"),
    _p("softmax_rows", "generic", "softmax", 63, 8, dtype="float16", params={"expect": "clean"},
       note="F.softmax(x, dim=-1), x (64, 8) float16 rows L apart (64-bit stride indexing)"),
    _p("layer_norm_rows", "generic", "layer_norm", 63, 8, dtype="float16", params={"expect": "clean"},
       note="F.layer_norm(x, (8,)), x (64, 8) float16 rows L apart"),
    _p("rms_norm_rows", "generic", "rms_norm", 63, 8, dtype="float16", params={"expect": "clean"},
       note="rms_norm(x), x (64, 8) float16 rows L apart"),
    _p("transpose_copy_rows", "generic", "transpose_copy", 63, 8, dtype="uint8", params={"expect": "clean"},
       note="x.transpose(0, 1).contiguous(), x (64, 8) uint8 rows L apart"),
    # -- quantized matmuls: the weight-row offset n * K in uint (rows probes)
    _p("int4mm_rows", "qmm", "int4", K_ROWS, 1, limit=U32, dtype="uint8", landing=True,
       params={"N": (K_ROWS + 8, K_ROWS), "M": 1, "step": 4},
       note="torch._weight_int4pack_mm, K = 65536, N = 65544: channels n >= 65536 at n * K >= 2^32"),
    _p("int8mv_rows", "qmm", "int8_mv", K_ROWS, 1, limit=U32, dtype="int8", landing=True,
       params={"N": (K_ROWS + 32, K_ROWS), "M": 1, "step": 4},
       note="torch._weight_int8pack_mm, M = 1 (int8pack_mv), K = 65536, N = 65568: rows at n * K >= 2^32"),
    _p("int8mm_rows", "qmm", "int8_mm", K_ROWS, 1, limit=U32, dtype="int8", landing=True,
       params={"N": (K_ROWS + 64, K_ROWS), "M": 12, "step": 1},
       note="torch._weight_int8pack_mm, M = 12 (large_m_int8pack_mm), K = 65536, N = 65600"),
]
PROBE_BY_NAME = {p.name: p for p in PROBES}


def select(pattern: str = "") -> list:
    return LS.select(pattern, PROBES)


def expect_clean(p: Probe) -> bool:
    return p.P("expect") == "clean"


# ----------------------------------------------------------------------------- geometry (no GPU)

def _layout(p: Probe, L: int):
    """(shape, strides, values, extra bytes) of the strided operand."""
    k = p.kind
    i2 = np.indices
    if p.op == "sdpa":
        d = 64
        if k in ("prefill_k", "prefill_v", "prefill_q", "prefill_v_step", "prefill_k_step", "prefill_v_stride"):
            n = {"prefill_v_step": 33, "prefill_k_step": 33, "prefill_v_stride": 2}.get(k, 32)
            v = np.zeros((1, 1, n, d))
            if k in ("prefill_k", "prefill_k_step"):
                v[0, 0, 2:, 0] = -64.0                     # keys >= 2 hidden by the score
            elif k == "prefill_q":
                v[0, 0, :, 0] = 8.0
            else:
                v[0, 0, n - 1] = 2.0                       # the visible key n-1 carries 2
            return (1, 1, n, d), (n * L, n * L, L, 1), v, 0
        if k == "prefill_mask_q":
            m = np.full((1, 1, 32, 32), -1000.0)              # additive: keys >= 2 hidden
            m[..., :2] = 0.0
            return (1, 1, 32, 32), (32 * L, 32 * L, L, 1), m, 0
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
    if p.op == "intmm":
        if k in ("mpp_a", "uchar_a"):
            i, j = i2((64, 64))
            return (64, 64), (L, 1), ((i + 2 * j) % 5 + 1).astype(np.float64), 0
        if k == "mm_a":
            i, j = i2((32, 64))
            return (32, 64), (L, 1), (((2 * i + j) % 3) == 0).astype(np.float64), 0
    if p.op == "generic":
        i, j = i2((64, 8))
        return (64, 8), (L, 1), (1 + (i * 37 + j * 11) % 64).astype(np.float64), 0
    raise KeyError(f"no layout for {p.name}")


def _overlaps(g: Geom) -> bool:
    if not g.landing:
        return False
    rel, _ = LS._rel_offsets(g.view.shape, g.view.strides)
    return bool(set(g.landing) & set((g.offset + rel).tolist()))


def geometry(p: Probe, mode: str) -> Geom:
    """Layout of one run (no torch needed). Strided probes: large_stride.geometry with this
    module's layouts; a uint landing that would hit an element of the view itself (it cannot be
    moved by an offset: the wrapped address is relative to the view start) bumps the trigger
    stride until it does not."""
    if mode not in ("trigger", "control", "same"):
        raise ValueError(mode)
    if p.op == "qmm":
        return _rows_geometry(p, mode)
    lt, lc = p.pair()
    if mode == "control":
        return LS.geometry(p, mode, layout=_layout, L=lc)
    L = lt
    for _ in range(4096):
        g = LS.geometry(p, mode, layout=_layout, L=L)
        if not _overlaps(g):
            return g
        L += p.align
    raise ValueError(f"{p.name}: no trigger stride with a landing outside the view")


def _rows_geometry(p: Probe, mode: str) -> Geom:
    nt, nc = p.P("N")
    n = nc if mode == "control" else nt
    k, step = K_ROWS, p.P("step")
    g = Geom(p.name, mode, n, p.dtype)
    last = (n - 1) // step * step              # largest row index the kernel multiplies by K
    g.max_row_offset = last * k
    rows = np.arange(0, n, step)
    g.wrapping = int((rows * k > p.limit).sum())
    wrapped = [r for r in range(n) if r * k > p.limit or (r // step * step) * k > p.limit]
    if p.landing and mode != "control":
        g.landing = sorted(r - TWO32 // k for r in wrapped)       # rows the wrapped rows read
    row_bytes = k // 2 if p.kind == "int4" else k
    g.nelem = n * row_bytes
    m = p.P("M")
    scales = (k // 256) * n * 2 * 4 if p.kind == "int4" else n * 4
    g.nbytes = g.nelem + scales + m * (k + n) * 4 + (64 << 20)
    g.extra = {"N": n, "K": k, "row_bytes": row_bytes, "wrapped_rows": [wrapped[0], wrapped[-1]] if wrapped else []}
    return g


def row_values(g: Geom) -> np.ndarray:
    """Per-row weight value w_n (1..7) of a rows probe; `same` copies the values of the wrapped
    rows into the rows their offsets land on."""
    w = np.arange(g.extra["N"]) % 7 + 1
    if g.mode == "same":
        k = g.extra["K"]
        for r in g.landing:
            w[r] = w[r + TWO32 // k]
    return w


# ----------------------------------------------------------------------------- execution (torch)

def _tdt(torch, name):
    return {"bfloat16": torch.bfloat16, "float16": torch.float16, "uint8": torch.uint8, "int8": torch.int8,
            "bool": torch.bool, "int32": torch.int32, "float32": torch.float32}[name]


def build_buffer(torch, g: Geom):
    """1-D zero buffer on MPS plus the entries (each written from a small MPS tensor). Returns
    (buffer, entries_ok, landing_zero): every entry and the landing area are read back through
    contiguous slices (64-bit byte offsets) to check the buffer holds what the reference assumes."""
    dt = _tdt(torch, g.dtype)
    # allocated as (rows, BUF_W): older releases (2.9.1) refuse a 1-D MPSGraph fill of > INT_MAX
    buf = torch.zeros((LS._round_up(g.nelem, LS.BUF_W) // LS.BUF_W, LS.BUF_W), dtype=dt, device="mps").view(-1)
    for off, v in g.entries:
        src = torch.from_numpy(np.asarray(v, bool if g.dtype == "bool" else np.float64)).to(dt).to("mps")
        buf[off:off + len(v)] = src
    torch.mps.synchronize()
    ok = True
    for off, v in g.entries:
        got = buf[off:off + len(v)].cpu().to(torch.float64).numpy()
        ok = ok and bool(np.array_equal(got, np.asarray(v, np.float64)))
    land_zero = None
    if g.landing:
        land = set(g.landing)
        written = {off + i for off, v in g.entries for i in range(len(v))}
        free = sorted(land - written)
        land_zero = all(float(buf[x:x + 1].cpu().to(torch.float64)[0]) == 0.0 for x in free[:64])
    return buf, ok, land_zero


def _ops(torch, p: Probe):
    """(fn(view) -> outputs, ref(logical numpy view) -> outputs, cpu_fn(cpu view) -> outputs)."""
    import torch.nn.functional as F
    k, dev = p.kind, "mps"
    f16 = _tdt(torch, p.dtype) if p.dtype in ("float16", "bfloat16") else torch.float16
    if p.op == "sdpa":
        d = 64
        sd = F.scaled_dot_product_attention

        def q_k(n_q, n_k, visible=None, q8=True, heads=1):
            q = torch.zeros((1, heads, n_q, d), dtype=f16)
            if q8:
                q[..., 0] = 8
            kk = torch.zeros((1, heads, n_k, d), dtype=f16)
            if visible is not None:
                kk[..., 0] = -64
                kk[..., list(visible), 0] = 0
            return q, kk

        def v_of(n_k, visible=(0, 1), heads=1):
            v = torch.full((1, heads, n_k, d), 4, dtype=f16)
            v[..., visible[0], :] = 0
            v[..., visible[1], :] = 2
            return v

        def mk(make):          # the same call on MPS and on the CPU (float32 there)
            return (lambda x: [make(x, dev, f16)]), (lambda x: [make(x, "cpu", torch.float32)])

        one = lambda n_q, heads=1: [np.ones((1, heads, n_q, d))]
        if k in ("prefill_v", "prefill_v_step", "prefill_v_stride"):
            n = {"prefill_v_step": 33, "prefill_v_stride": 2}.get(k, 32)
            q, kk = q_k(32, n, visible=(0, n - 1))
            f, c = mk(lambda v, de, dt: sd(q.to(de, dt), kk.to(de, dt), v.to(dt), scale=1.0))
            return f, (lambda v: one(32)), c
        if k in ("prefill_k", "prefill_k_step"):
            n = 33 if k == "prefill_k_step" else 32
            q, _ = q_k(32, n)
            v = v_of(n)
            f, c = mk(lambda kk, de, dt: sd(q.to(de, dt), kk.to(dt), v.to(de, dt), scale=1.0))
            return f, (lambda kk: one(32)), c
        if k == "prefill_q":
            _, kk = q_k(32, 32, visible=(0, 1))
            v = v_of(32)
            f, c = mk(lambda q, de, dt: sd(q.to(dt), kk.to(de, dt), v.to(de, dt), scale=1.0))
            return f, (lambda q: one(32)), c
        if k in ("prefill_mask_q", "vec_mask_q", "vec2pass_mask_q"):
            n_q, n = {"prefill_mask_q": (32, 32), "vec_mask_q": (8, 8), "vec2pass_mask_q": (8, 1024)}[k]
            q, kk = q_k(n_q, n, q8=False)
            v = v_of(n)
            f, c = mk(lambda m, de, dt: sd(q.to(de, dt), kk.to(de, dt), v.to(de, dt),
                                           attn_mask=m if m.dtype == torch.bool else m.to(dt), scale=1.0))
            return f, (lambda m: one(n_q)), c
        if k in ("vec_mask_kv", "vec_mask_kv_step"):
            n = 32 if k == "vec_mask_kv" else 33
            q, kk = q_k(1, n, q8=False)
            v = v_of(n, visible=(0, n - 1))
            f, c = mk(lambda m, de, dt: sd(q.to(de, dt), kk.to(de, dt), v.to(de, dt), attn_mask=m, scale=1.0))
            return f, (lambda m: one(1)), c
        if k == "vec_mask_head":
            q, kk = q_k(1, 8, q8=False, heads=32)
            v = v_of(8, heads=32)
            f, c = mk(lambda m, de, dt: sd(q.to(de, dt), kk.to(de, dt), v.to(de, dt), attn_mask=m, scale=1.0))
            return f, (lambda m: one(1, 32)), c
    if p.op == "intmm":
        mm = lambda a, b: (np.asarray(a).astype(np.int64) @ np.asarray(b).astype(np.int64)).astype(np.float64)
        if k in ("mpp_a", "uchar_a"):
            b = torch.ones((64, 64), dtype=torch.int8)
            return (lambda a: [torch._int_mm(a, b.to(dev))]), (lambda v: [mm(v, np.ones((64, 64)))]), \
                   (lambda a: [torch._int_mm(a, b)])
        if k == "mm_a":
            b = torch.ones((64, 4), dtype=torch.int8)
            return (lambda a: [torch.mm(a, b.to(dev))]), (lambda v: [mm(v, np.ones((64, 4)))]), \
                   (lambda a: [torch.mm(a, b)])
    if p.op == "generic":
        if k == "gather":
            idx = torch.from_numpy((np.indices((64, 8))[1] * 3 + np.indices((64, 8))[0]) % 8)
            fn = lambda x, i: [torch.gather(x, 1, i)]
            return (lambda x: fn(x, idx.to(dev))), \
                   (lambda v: [np.take_along_axis(v, idx.numpy(), 1)]), (lambda x: fn(x, idx))
        if k == "sum":
            fn = lambda x: [x.sum(1), x.sum()]
            return fn, (lambda v: [v.sum(1), v.sum()]), fn
        if k == "softmax":
            fn = lambda x: [F.softmax(x.float(), dim=-1)]
            def _ref_sm(v):
                z = v - v.max(axis=-1, keepdims=True)
                e = np.exp(z)
                return [e / e.sum(axis=-1, keepdims=True)]
            return fn, _ref_sm, fn
        if k == "layer_norm":
            fn = lambda x: [F.layer_norm(x.float(), (8,))]
            def _ref_ln(v):
                m = v.mean(axis=-1, keepdims=True)
                var = ((v - m) ** 2).mean(axis=-1, keepdims=True)
                return [(v - m) / np.sqrt(var + 1e-5)]
            return fn, _ref_ln, fn
        if k == "rms_norm":
            fn = lambda x: [x.float() * torch.rsqrt((x.float() ** 2).mean(dim=-1, keepdim=True) + 1e-5)]
            return fn, (lambda v: [v / np.sqrt((v ** 2).mean(axis=-1, keepdims=True) + 1e-5)]), fn
        if k == "transpose_copy":
            fn = lambda x: [x.transpose(0, 1).contiguous()]
            return fn, (lambda v: [np.ascontiguousarray(v.T)]), fn
    raise KeyError(p.name)


def _np(torch, ys):
    return [y.detach().to("cpu").to(torch.float64).numpy() for y in ys]


def run_strided(torch, p: Probe, g: Geom) -> dict:
    buf, entries_ok, land_zero = build_buffer(torch, g)
    x = buf.as_strided(g.view.shape, g.view.strides, g.offset)
    logical = LS.simulate(g)
    fn, ref, cpu_fn = _ops(torch, p)
    exp = ref(logical)
    gpu = _np(torch, fn(x))
    torch.mps.synchronize()
    res = {"entries_ok": entries_ok, "landing_zero": land_zero,
           "view_check": bool(np.array_equal(logical, np.asarray(g.view.values, np.float64)))}
    oks, wrong, where = [], 0, []
    for i, (a, e) in enumerate(zip(gpu, exp)):
        ok, nb, w = LS._cmp(a, e)
        oks.append(ok)
        wrong += max(nb, 0)
        where += [dict(out=i, **d) if isinstance(d, dict) else d for d in w]
    res["gpu_ok"] = all(oks)
    res["wrong"] = wrong
    res["where"] = where[:6]
    res["wrong_positions"] = LS._positions(gpu, exp)
    copy = x.contiguous()
    res["copy_ok"] = all(LS._cmp(a, e)[0] for a, e in zip(_np(torch, fn(copy)), exp))
    try:
        xc = copy.cpu()
        res["cpu_ok"] = all(LS._cmp(a, e)[0] for a, e in zip(_np(torch, cpu_fn(xc)), exp))
    except Exception as e:  # noqa: BLE001  (an op without a CPU kernel)
        res["cpu_ok"] = None
        res["cpu_error"] = f"{type(e).__name__}: {str(e)[:160]}"
    if not (entries_ok and res["view_check"]) or land_zero is False:
        res["gpu_ok"] = None                     # the buffer is not what the reference assumes
        res["error"] = "buffer check failed (entries / landing area)"
    del x, copy, buf
    return res


def _rows_weight(torch, p: Probe, g: Geom, w: np.ndarray):
    """The (N, K) weight on MPS with row n = w[n] (int8), or the int4-packed (N/8, K/32, 32, 1)
    int32 tensor whose row n holds nibbles w[n] (byte w | w << 4)."""
    n, k = g.extra["N"], g.extra["K"]
    if p.kind == "int4":
        vals, dt, width = (w | (w << 4)).astype(np.uint8), torch.uint8, k // 2
    else:
        vals, dt, width = w.astype(np.int8), torch.int8, k
    wb = torch.from_numpy(vals).to("mps")
    b = torch.empty((n, width), dtype=dt, device="mps")
    for r0 in range(0, n, 4096):               # 128-256 MiB pieces (no single > 2^31-byte copy)
        r1 = min(n, r0 + 4096)
        b[r0:r1].copy_(wb[r0:r1, None].expand(r1 - r0, width))
    return b


def _rows_weight_ok(torch, b, vals: np.ndarray, rows) -> bool:
    """Rows of the weight read back through contiguous slices (64-bit byte offsets)."""
    for r in rows:
        got = b[r].cpu().numpy()
        if not (got == vals[r]).all():
            return False
    return True


def _rows_call(torch, p: Probe, a, b, n):
    """The public call on weight rows `b` ((n, K/2) uint8 packed or (n, K) int8)."""
    k = K_ROWS
    if p.kind == "int4":
        bp = b.view(torch.int32).view(n // 8, k // 32, 32, 1)
        sz = torch.zeros((k // 256, n, 2), dtype=torch.float32, device=a.device)
        sz[..., 0] = 1.0
        sz[..., 1] = 8.0                       # zero point: dequantised value = nibble
        return torch._weight_int4pack_mm(a, bp, 256, sz)
    return torch._weight_int8pack_mm(a, b, torch.ones(n, dtype=torch.float32, device=a.device))


def run_rows(torch, p: Probe, g: Geom) -> dict:
    n, k, m = g.extra["N"], g.extra["K"], p.P("M")
    w = row_values(g)
    b = _rows_weight(torch, p, g, w)
    vals = (w | (w << 4)).astype(np.uint8) if p.kind == "int4" else w.astype(np.int8)
    check_rows = sorted(set(list(range(0, n, 997)) + list(range(max(0, n - 64), n)) + g.landing))
    weight_ok = _rows_weight_ok(torch, b, vals, check_rows)
    a = torch.ones((m, k), dtype=torch.float32, device="mps")
    y = _rows_call(torch, p, a, b, n).cpu().to(torch.float64).numpy()
    exp = np.broadcast_to((k * w).astype(np.float64)[None], (m, n))
    ok, nb, where = LS._cmp(y, exp)
    bad_cols = np.flatnonzero((y != exp).any(0))
    res = {"gpu_ok": ok, "wrong": nb, "where": where,
           "wrong_positions": [[0, int(c)] for c in bad_cols[:64]],
           "wrong_columns": [int(bad_cols[0]), int(bad_cols[-1]), int(len(bad_cols))] if len(bad_cols) else []}
    if len(bad_cols):
        c = int(bad_cols[0])
        res["sample"] = {"col": c, "got": float(y[0, c]), "exp": float(exp[0, c]),
                         "value_of_row_c_minus_65536": float(k * w[c - TWO32 // k]) if c >= TWO32 // k else None}
    del y
    # the last rows (the wrapped ones in a trigger run) as a small contiguous weight
    rows = 8 if p.kind == "int4" else 32
    r0 = n - rows
    bs = b[r0:].contiguous()
    exp_s = np.broadcast_to((k * w[r0:]).astype(np.float64)[None], (m, rows))
    ys = _rows_call(torch, p, a, bs, rows).cpu().to(torch.float64).numpy()
    res["copy_ok"] = bool(np.array_equal(ys, exp_s))
    if p.kind == "int4":
        res["cpu_ok"] = None                   # the CPU op uses another packing
    else:
        yc = _rows_call(torch, p, a.cpu(), bs.cpu(), rows).to(torch.float64).numpy()
        res["cpu_ok"] = bool(np.array_equal(yc, exp_s))
    res["note"] = f"copy/cpu: weight rows {r0}..{n - 1} as a small contiguous weight"
    res["weight_ok"] = weight_ok
    if not weight_ok:
        res["gpu_ok"] = None                     # the weight is not what the reference assumes
        res["error"] = "weight check failed (rows read back differ)"
    return res


def run_one(name: str, mode: str) -> dict:
    """One run of one probe in this process (needs torch with MPS)."""
    import torch
    p = PROBE_BY_NAME[name]
    g = geometry(p, mode)
    t0 = time.time()
    torch.mps.empty_cache()
    base = {"probe": name, "mode": mode, "L": g.L, "mult": p.mult, "limit": p.limit,
            "max_row_offset": g.max_row_offset, "over_limit": g.max_row_offset > p.limit,
            "landing": g.landing[:4], "buffer_gib": round(g.nelem * LS.ESIZE[p.dtype] / 2 ** 30, 3),
            "version": torch.__version__}
    try:
        r = run_rows(torch, p, g) if p.op == "qmm" else run_strided(torch, p, g)
    except Exception as e:  # noqa: BLE001
        r = {"error": f"{type(e).__name__}: {str(e)[:300]}"}
    base.update(r)
    try:
        base["peak_gib"] = round(torch.mps.driver_allocated_memory() / 2 ** 30, 3)
    except Exception:  # noqa: BLE001
        pass
    base["seconds"] = round(time.time() - t0, 1)
    return base


# ----------------------------------------------------------------------------- orchestration

def check_probe(p: Probe, python: str, **kw) -> dict:
    """large_stride.check_probe with this module's runner, geometry and the torch KnownBug labels.
    A CONFIRMED finding on an `expect="clean"` probe is a false-positive candidate (`fp_candidate`)."""
    f = LS.check_probe(p, python, lib="torch", module=MODULE, geom=geometry, **kw)
    if expect_clean(p):
        f["expect"] = "clean"
        f["fp_candidate"] = f["tier"] == "CONFIRMED"
    return f


def label(p: Probe, version: str = "") -> str:
    return LS.label(p, version, "torch")


def run_family(python: str, pattern: str = "", **kw) -> list:
    return LS.run_family(python, pattern, probes=PROBES, check=check_probe, name="large-stride torch", **kw)


summary_lines = LS.summary_lines


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="large-stride 32-bit index-overflow probes (PyTorch MPS)")
    ap.add_argument("--run", nargs=2, metavar=("PROBE", "MODE"), help="one run in this process")
    ap.add_argument("--python", default=sys.executable, help="interpreter with the torch under test")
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
            print(f"{p.name:24s} {p.op:8s} L={g.L:<11d} ctl={geometry(p, 'control').L:<11d} "
                  f"{g.nbytes / 2 ** 30:5.2f} GB {'landing ' if p.landing else ''}"
                  f"{'(control) ' if expect_clean(p) else ''}{p.note}")
        return 0
    loadwait.set_limit(a.max_load)
    res = run_family(a.python, a.probes, max_gb=a.max_gb, out=a.out)
    print("\n".join(summary_lines(res)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
