"""Metal 4 tensor operations: tensor descriptors and MetalPerformancePrimitives `matmul2d`
(docs/apple-gpu.md 7). Every rule here is MEASURED on M4 Pro
(tests/sem/test_sem_tensor_hw.py); what is not measured stops the launch or gives APPROX values.

Tensor descriptors (`air.init_strided_private_tensor` ...) live in thread memory, in the
alloca the kernel sizes with `air.get_descriptor_size_tensor`. The interpreter keeps the
fields there with ordinary stores (so copies and taint follow the memory model):

    +0  i64 base pointer      +8  i16 rank      +10 i8 element type (TENSOR_DTYPE)
    +11 i8 address space      +16 i32 extents[rank], then i32 strides[rank] (in elements)

Index 0 is the innermost extent: a row-major R x C matrix has extents (C, R) and strides
(1, row stride). An element outside the extents is never accessed: reads give 0, writes are
dropped (the operation's edge checking).

`matmul2d` cooperative tensors are thread-private arrays of the operand's element type that
the kernel allocates (`..._data_size`) and reaches through `..._get_element_pointer`. Element i
of thread t holds the logical (row, col) of `layout`: 8 x 8 blocks with the simdgroup_matrix
fragment (lane l owns (row, col) and (row, col + 1)); the SIMD-groups of the scope tile the
blocks as a grid (GRIDS), each walks its blocks column-fastest. `run` is a collective of its
execution scope (one SIMD-group, or the whole threadgroup for execution_simdgroups<N>, N > 1):
for each output element acc = (multiply_accumulate ? C : 0), then acc = fma_fp32(A[m, k],
B[k, n], acc) for k ascending, fp32 denormals flushed (inputs, accumulator, result), then one
rounding to the destination type; int8 x int8 -> int32 sums exactly (mod 2^32).

Every finding of a launch that uses tensor operations is a preview finding (source
"tensor-op", findings.gate_preview): `Machine.add_finding`.
"""
from __future__ import annotations

import re
from functools import lru_cache

import numpy as np
from air_ref.ast import FloatType, IntType

from airlean.hazard.assumptions import SIMD_WIDTH as SIMD
from airlean.lean.findtext import TENSOR_PREFIXES

from . import fp
from .compile import sext
from .state import YIELD, approx_shadow, comb, summarize

# element type of air.init_strided_private_tensor (its last argument)
TENSOR_DTYPE = {0: "f32", 1: "f16", 2: "bf16", 3: "i8", 4: "u8", 5: "i16", 6: "u16", 7: "i32",
                8: "u32"}
# MetalPerformancePrimitives data type codes (MPPTensorOpsTypes.h)
MPP_DTYPE = {0x10000020: "f32", 0x10000010: "f16", 0x90000010: "bf16", 0x20000008: "i8",
             8: "u8", 0x20000010: "i16", 16: "u16", 0x20000020: "i32", 32: "u32"}
# type tokens of the function names
NAME_DTYPE = {"f32": "f32", "f16": "f16", "b16": "bf16", "bf": "bf16", "i8": "i8", "ui8": "u8",
              "i32": "i32"}
TYPES = {"f32": FloatType("float"), "f16": FloatType("half"), "bf16": FloatType("bfloat"),
         "i8": IntType(8), "u8": IntType(8), "i16": IntType(16), "u16": IntType(16),
         "i32": IntType(32), "u32": IntType(32)}
SIZE = {"f32": 4, "f16": 2, "bf16": 2, "i8": 1, "u8": 1, "i16": 2, "u16": 2, "i32": 4, "u32": 4}
ROUND = {"f32": fp.r32, "f16": fp.r16, "bf16": fp.rbf16}

# (left, right, destination) element types whose results were compared bit for bit with the
# GPU (relaxed_precision false and true); other combinations give APPROX results
EXACT_TYPES = {("f32", "f32", "f32"), ("f16", "f16", "f32"), ("f16", "f16", "f16"),
               ("bf16", "bf16", "f32"), ("bf16", "bf16", "bf16"), ("f32", "f16", "f32"),
               ("f16", "f32", "f32"), ("f32", "bf16", "f32"), ("bf16", "f32", "f32"),
               ("f16", "bf16", "f32"), ("bf16", "f16", "f32"),
               ("i8", "i8", "i32"), ("u8", "u8", "i32")}
# (rows, cols, SIMD-groups) -> (grid rows, grid cols) of the SIMD-groups over the 8 x 8
# blocks of a cooperative tensor, MEASURED; one SIMD-group needs no entry. Other shapes use
# _guess_grid and give APPROX values and coordinates.
GRIDS = {
    (16, 64, 2): (1, 2), (32, 64, 2): (1, 2), (16, 128, 2): (1, 2), (32, 128, 2): (1, 2),
    (64, 64, 2): (2, 1), (16, 32, 2): (1, 2), (32, 16, 2): (2, 1), (64, 32, 2): (2, 1),
    (64, 16, 2): (2, 1), (32, 32, 2): (2, 1), (128, 128, 2): (2, 1),
    (64, 64, 4): (2, 2), (64, 32, 4): (2, 2), (64, 16, 4): (4, 1), (32, 32, 4): (2, 2),
    (16, 64, 4): (1, 4), (32, 64, 4): (2, 2), (64, 128, 4): (2, 2), (128, 128, 4): (2, 2),
    (16, 256, 4): (1, 4), (256, 16, 4): (4, 1),
    (64, 256, 8): (2, 4), (64, 128, 8): (2, 4), (128, 64, 8): (4, 2), (128, 128, 8): (4, 2),
    (32, 256, 8): (1, 8), (128, 32, 8): (2, 4),
}
CONV = "__tensorops_impl_convolution2d_op_"
CONV_CT = "__tensorops_impl_conv2d_cooperative_destination_"
# (activation, weights, destination) element types of convolution2d compared bit for bit with
# the GPU; other combinations give APPROX results
CONV_EXACT = {("f32", "f32", "f32"), ("f16", "f16", "f16"), ("f16", "f16", "f32"),
              ("bf16", "bf16", "bf16"), ("bf16", "bf16", "f32"), ("i8", "i8", "i32"),
              ("u8", "i8", "i32"), ("u8", "u8", "i32"), ("i8", "u8", "i32")}
# names of the calls this module handles
PREFIXES = TENSOR_PREFIXES
H_BASE, H_RANK, H_DTYPE, H_SPACE, H_EXT = 0, 8, 10, 11, 16
DYNAMIC = (-1, 0x7FFFFFFF)       # dynamic_extent and dynamic_length_v<int> as matmul2d k
I64, I32, I16, I8 = IntType(64), IntType(32), IntType(16), IntType(8)
NOT_JUDGED = "tensor operation: "


class _Stop(Exception):
    """A construct of a tensor operation the model does not cover: the launch stops."""


def _stop(M, what):
    M.stop_unsupported(f"{NOT_JUDGED}{what}")


# =========================================================================== layout

def _frag(lane):
    q = lane >> 2
    return (q & 4) + (lane >> 1) % 4, (q & 2) * 2 + (lane & 1) * 2


def _guess_grid(R, C, nsg):
    """Split the larger side first: 3 of the GRIDS entries differ. For unmeasured shapes, whose
    values and coordinates are APPROX."""
    gr = gc = 1
    step = 0
    while gr * gc < nsg:
        a, b = R // gr, C // gc
        if a > b or (a == b and step % 2 == 0):
            gr *= 2
        else:
            gc *= 2
        step += 1
    return gr, gc


@lru_cache(maxsize=4096)
def layout(R, C, nsg, t):
    """(row, col) of each element of thread t (index in the execution scope) of a cooperative
    R x C operand, and whether the layout is MEASURED. None when R x C does not split."""
    g = (1, 1) if nsg == 1 else GRIDS.get((R, C, nsg))
    exact = g is not None
    gr, gc = g or _guess_grid(R, C, nsg)
    if R % (8 * gr) or C % (8 * gc) or gr * gc != nsg:
        return None
    s, lane = divmod(t, SIMD)
    sr, sc = divmod(s, gc)
    fr, fc = _frag(lane)
    out = tuple((br * 8 + fr, bc * 8 + fc + j)
                for br in range(sr, R // 8, gr) for bc in range(sc, C // 8, gc) for j in (0, 1))
    return out, exact


def _index(rc, trans):
    """Tensor index (innermost first) of logical (row, col): (col, row), or (row, col) for a
    transposed operand."""
    r, c = rc
    return (r, c) if trans else (c, r)


# =========================================================================== memory helpers

def _ld(M, fr, p, sp, ty, line):
    return M.load_slow(fr, p, sp, M.codec(ty), 1, line)


def _st(M, fr, p, sp, ty, v, sv, line):
    M.store_slow(fr, p, sp, M.codec(ty), v, sv, 1, line)


def _int(v, bits=32):
    return sext(v, bits)


class Desc:
    """A tensor descriptor read from thread memory; sh combines the shadows of its fields."""
    __slots__ = ("base", "rank", "dtype", "space", "ext", "strides", "sh")

    def key(self):
        return self.base, self.rank, self.dtype, tuple(self.ext), tuple(self.strides)


def read_desc(M, fr, p, sp, line):
    d = Desc()
    sh = sp
    d.base, s = _ld(M, fr, p + H_BASE, sp, I64, line)
    sh = comb(sh, s)
    d.rank, s = _ld(M, fr, p + H_RANK, sp, I16, line)
    sh = comb(sh, s)
    code, s = _ld(M, fr, p + H_DTYPE, sp, I8, line)
    sh = comb(sh, s)
    d.space, s = _ld(M, fr, p + H_SPACE, sp, I8, line)
    d.dtype = TENSOR_DTYPE.get(code)
    if d.dtype is None or not 0 < d.rank <= 8:
        raise _Stop(f"tensor descriptor without a known element type or rank (line {line})")
    d.ext, d.strides = [], []
    for i in range(2 * d.rank):
        v, s = _ld(M, fr, p + H_EXT + 4 * i, sp, I32, line)
        sh = comb(sh, s)
        (d.ext if i < d.rank else d.strides).append(_int(v))
    d.sh = summarize(sh) if sh.__class__ is tuple else sh
    return d


def write_desc(M, fr, p, sp, d, line):
    sv = d.sh
    _st(M, fr, p + H_BASE, sp, I64, d.base, sv, line)
    _st(M, fr, p + H_RANK, sp, I16, d.rank, sv, line)
    code = next(k for k, v in TENSOR_DTYPE.items() if v == d.dtype)
    _st(M, fr, p + H_DTYPE, sp, I8, code, sv, line)
    _st(M, fr, p + H_SPACE, sp, I8, d.space, sv, line)
    for i, v in enumerate(d.ext + d.strides):
        _st(M, fr, p + H_EXT + 4 * i, sp, I32, v & 0xFFFFFFFF, sv, line)


def _addr(d, idx, line, free=()):
    """Address of the element at tensor index idx, or None outside the extents; the dimensions
    in `free` are not checked against their extents (convolution2d, MEASURED)."""
    off = 0
    for i, x in enumerate(idx):
        if not 0 <= x < d.ext[i] and i not in free:
            return None
        off += x * d.strides[i]
    if not -(1 << 31) <= off * SIZE[d.dtype] < (1 << 31):
        raise _Stop(f"tensor element offset beyond 2^31 bytes: address width not measured "
                    f"(line {line})")
    return d.base + off * SIZE[d.dtype]


def _value(v, dt):
    if dt in ROUND:
        return float(v)
    return sext(v, SIZE[dt] * 8) if dt[0] == "i" else v


# =========================================================================== entry

def make(C, ins, name, d):
    """Closure for a tensor-operation call, or None (the call stops the launch)."""
    args = ins.args
    if name.startswith("air.get_descriptor_size_tensor"):
        return _desc_size(C, ins, d)
    if name in ("air.init_strided_private_tensor.i32.global",
                "air.init_strided_private_tensor.i32.local") and len(args) in (6, 9):
        return _wrap(C, ins, _init_desc(C, ins, 1 if name.endswith("global") else 3))
    if name == "air.get_extent_private_tensor.i32" and len(args) in (3, 4):
        return _wrap(C, ins, _get_extent(C, ins, d))
    if name == "air.slice_private_tensor_private_tensor.s.i32" and len(args) == 5:
        return _wrap(C, ins, _slice(C, ins))
    if name in ("air.get_data_pointer_private_tensor.s.i32.global",
                "air.get_data_pointer_private_tensor.s.i32.local") and len(args) == 5:
        return _wrap(C, ins, _data_pointer(C, ins, d))
    if name.startswith((CONV, CONV_CT)):
        return _conv_make(C, ins, name, d)
    p = "__tensorops_impl_matmul2d_op_"
    if not name.startswith(p):
        return None
    rest = name[len(p):]
    if rest.startswith("run"):
        return _run(C, ins, name)
    helpers = {"cooperative_tensor_init": (13, _ct_init),
               "cooperative_tensor_data_size": (12, _ct_data_size),
               "cooperative_tensor_num_elements": (12, _ct_num_elements),
               "cooperative_tensor_get_element_pointer": (13, _ct_element_pointer),
               "cooperative_tensor_is_valid_element": (14, _ct_is_valid),
               "cooperative_tensor_get_coordinate": (16, _ct_coordinate)}
    if rest in helpers and len(args) == helpers[rest][0]:
        return _wrap(C, ins, helpers[rest][1](C, ins, d))
    m = re.fullmatch(r"cooperative_tensor_(load|store)_(dv|tg)_([a-z0-9]+)", rest)
    if m and m.group(3) in NAME_DTYPE and len(args) == (16 if m.group(1) == "load" else 15):
        return _wrap(C, ins, _ct_load_store(C, ins, m.group(1) == "load", NAME_DTYPE[m.group(3)]))
    return None


def _wrap(C, ins, f):
    M = C.M

    def g(fr):
        try:
            f(fr)
        except _Stop as e:
            _stop(M, str(e))
    return g


def _regs(C, ins):
    return [C.reg(a) for a in ins.args]


# =========================================================================== descriptors

def _desc_size(C, ins, d):
    """air.get_descriptor_size_tensor(rank, index bytes): our descriptor's size."""
    r, ib = _regs(C, ins)

    def f(fr):
        fr.R[d] = H_EXT + 16 + 2 * fr.R[r] * fr.R[ib]
        fr.S[d] = comb(fr.S[r], fr.S[ib])
    return f


def _init_desc(C, ins, space):
    """(desc*, i16 rank, base, i32* extents, i32* strides, i8 element type
    [, null, i32 0, i8 -1]): the last three (newer toolchains) must have these values."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        if len(regs) == 9 and (R[regs[6]] != 0 or R[regs[7]] != 0 or R[regs[8]] != 0xFF):
            raise _Stop(f"tensor descriptor with a resource argument (line {line})")
        d = Desc()
        d.rank, d.base, d.space = R[regs[1]], R[regs[2]], space
        d.dtype = TENSOR_DTYPE.get(R[regs[5]])
        if d.dtype is None or not 0 < d.rank <= 8:
            raise _Stop(f"tensor element type {R[regs[5]]} or rank {d.rank} (line {line})")
        sh = comb(comb(S[regs[1]], S[regs[2]]), S[regs[5]])
        d.ext, d.strides = [], []
        for arr, out in ((regs[3], d.ext), (regs[4], d.strides)):
            for i in range(d.rank):
                v, s = _ld(M, fr, R[arr] + 4 * i, S[arr], I32, line)
                out.append(_int(v))
                sh = comb(sh, s)
        d.sh = summarize(sh)
        write_desc(M, fr, R[regs[0]], S[regs[0]], d, line)
    return f


def _get_extent(C, ins, d):
    """(desc*, i16 rank, i16 dim [, i16 0])."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        if len(regs) == 4 and R[regs[3]] != 0:
            raise _Stop(f"get_extent with a non-zero fourth argument (line {line})")
        dim = R[regs[2]]
        if dim >= R[regs[1]]:
            raise _Stop(f"get_extent of dimension {dim} (line {line})")
        v, s = _ld(M, fr, R[regs[0]] + H_EXT + 4 * dim, S[regs[0]], I32, line)
        fr.R[d] = v
        fr.S[d] = comb(s, S[regs[2]])
    return f


def _slice(C, ins):
    """(dst*, src*, i16 rank, i32* offsets, i32* extents): the source moved by the offsets
    (in elements, through the strides), with the given extents."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        d = read_desc(M, fr, R[regs[1]], S[regs[1]], line)
        sh = d.sh
        off = 0
        for i in range(d.rank):
            o, s1 = _ld(M, fr, R[regs[3]] + 4 * i, S[regs[3]], I32, line)
            e, s2 = _ld(M, fr, R[regs[4]] + 4 * i, S[regs[4]], I32, line)
            off += _int(o) * d.strides[i]
            d.ext[i] = _int(e)
            sh = comb(comb(sh, s1), s2)
        d.base += off * SIZE[d.dtype]
        d.sh = summarize(sh)
        write_desc(M, fr, R[regs[0]], S[regs[0]], d, line)
    return f


def _data_pointer(C, ins, d):
    """(desc*, i16 rank, i32* index, i8 element type, i16 0) -> the element's address (tensor
    element access). An index outside the extents stops: not measured."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        desc = read_desc(M, fr, R[regs[0]], S[regs[0]], line)
        if R[regs[4]] != 0 or TENSOR_DTYPE.get(R[regs[3]]) != desc.dtype:
            raise _Stop(f"tensor element pointer of another element type (line {line})")
        sh, idx = desc.sh, []
        for i in range(desc.rank):
            v, s = _ld(M, fr, R[regs[2]] + 4 * i, S[regs[2]], I32, line)
            idx.append(_int(v))
            sh = comb(sh, s)
        a = _addr(desc, idx, line)
        if a is None:
            raise _Stop(f"tensor element {idx} outside the extents {desc.ext} (line {line})")
        fr.R[d] = a
        fr.S[d] = sh
    return f


# =========================================================================== cooperative tensors

def _prefix(R, regs):
    """(operand index, m, n, k, transpose_left, transpose_right) of the leading arguments."""
    return (R[regs[0]], _int(R[regs[1]]), _int(R[regs[2]]), _int(R[regs[3]]),
            R[regs[4]] & 1, R[regs[5]] & 1)


def _operand(R, regs, types, nsg_reg, line):
    """(rows, cols, transposed, element type, SIMD-groups) of the cooperative operand."""
    op, m, n, k, tl, tr = _prefix(R, regs)
    dims = {0: (m, k, tl), 1: (k, n, tr), 2: (m, n, 0)}.get(op)
    if dims is None or (op < 2 and k in DYNAMIC) or min(m, n) <= 0:
        raise _Stop(f"cooperative tensor of operand {op} with m, n, k = {m}, {n}, {k} "
                    f"(line {line})")
    dt = MPP_DTYPE.get(R[regs[types[min(op, 2)]]])
    if dt is None:
        raise _Stop(f"cooperative tensor element type {R[regs[types[op]]]:#x} (line {line})")
    nsg = 1
    if nsg_reg is not None:
        t = R[regs[nsg_reg]]
        if t <= 0 or t % SIMD:
            raise _Stop(f"execution scope of {t} threads (line {line})")
        nsg = t // SIMD
    return dims[0], dims[1], dims[2], dt, nsg


def _layout_of(R, C_, nsg, t, line):
    lay = layout(R, C_, nsg, t)
    if lay is None:
        raise _Stop(f"cooperative tensor of {R} x {C_} over {nsg} SIMD-groups (line {line})")
    return lay


def _scope_index(th, nsg):
    return th.lane if nsg == 1 else th.tidx


def _ct_init(C, ins, d):
    """(prefix, storage, left, right, destination types, threads): checks the shape only;
    the storage stays uninitialised."""
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R_, C_, _, _, nsg = _operand(fr.R, regs, (9, 10, 11), 12, line)
        _layout_of(R_, C_, nsg, 0, line)
    return f


def _ct_data_size(C, ins, d):
    """(prefix, left, right, destination types, threads) -> bytes of the storage."""
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R_, C_, _, dt, nsg = _operand(fr.R, regs, (8, 9, 10), 11, line)
        fr.R[d] = len(_layout_of(R_, C_, nsg, 0, line)[0]) * SIZE[dt]
        fr.S[d] = 0
    return f


def _ct_num_elements(C, ins, d):
    """(prefix, storage, left, right types, threads) -> elements per thread."""
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R = fr.R
        op, m, n, k, tl, tr = _prefix(R, regs)
        dims = {0: (m, k), 1: (k, n), 2: (m, n)}.get(op)
        t = R[regs[11]]
        if dims is None or min(dims) <= 0 or t <= 0 or t % SIMD:
            raise _Stop(f"num_elements of operand {op} (line {line})")
        fr.R[d] = len(_layout_of(dims[0], dims[1], t // SIMD, 0, line)[0])
        fr.S[d] = 0
    return f


def _ct_element_pointer(C, ins, d):
    """(prefix, storage, i16 index, left, right, destination types) -> storage + index *
    element size; index 0xffff is the storage itself (what `run` is given)."""
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        _, _, _, dt, _ = _operand(R, regs, (10, 11, 12), None, line)
        i = R[regs[9]]
        fr.R[d] = R[regs[8]] + (0 if i == 0xFFFF else i * SIZE[dt])
        fr.S[d] = comb(S[regs[8]], S[regs[9]])
    return f


def _ct_is_valid(C, ins, d):
    """(prefix, storage, i16 index, left, right, destination types, threads)."""
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R_, C_, _, _, nsg = _operand(fr.R, regs, (10, 11, 12), 13, line)
        lay, _ = _layout_of(R_, C_, nsg, 0, line)
        fr.R[d] = int(fr.R[regs[9]] < len(lay))
        fr.S[d] = fr.S[regs[9]]
    return f


def _ct_coordinate(C, ins, d):
    """(prefix, storage, i16 index, out*, coordinate type, threads, left, right, destination
    types): writes the element's tensor index (innermost first) to out."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        R_, C_, trans, _, nsg = _operand(R, regs, (13, 14, 15), 12, line)
        ct = MPP_DTYPE.get(R[regs[11]])
        if ct not in ("i32", "u32", "i16", "u16"):
            raise _Stop(f"coordinate type {R[regs[11]]:#x} (line {line})")
        lay, exact = _layout_of(R_, C_, nsg, _scope_index(fr.th, nsg), line)
        i = R[regs[9]]
        if i >= len(lay):
            raise _Stop(f"coordinate of element {i} of {len(lay)} (line {line})")
        sh = S[regs[9]] if exact else approx_shadow(S[regs[9]])
        for j, x in enumerate(_index(lay[i], trans)):
            _st(M, fr, R[regs[10]] + j * SIZE[ct], S[regs[10]], TYPES[ct], x, sh, line)
    return f


def _ct_load_store(C, ins, load, tdt):
    """store: (prefix, storage, desc*, descriptor kind, left, right, destination types,
    threads); load: (prefix, storage, desc*, descriptor kind, rank, types, threads). Each
    thread moves its own elements; outside the tensor's extents a load gives 0 and a store
    writes nothing (MEASURED)."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line
    t0 = 12 if load else 11

    def f(fr):
        R, S = fr.R, fr.S
        R_, C_, trans, dt, nsg = _operand(R, regs, (t0, t0 + 1, t0 + 2), t0 + 3, line)
        if R[regs[10]] != 2 or dt != tdt:
            raise _Stop(f"cooperative {'load' if load else 'store'} of a {tdt} tensor of kind "
                        f"{R[regs[10]]} into {dt} elements (line {line})")
        desc = read_desc(M, fr, R[regs[9]], S[regs[9]], line)
        if desc.rank != 2 or desc.dtype != tdt:
            raise _Stop(f"cooperative {'load' if load else 'store'} with a rank {desc.rank} "
                        f"{desc.dtype} tensor (line {line})")
        lay, exact = _layout_of(R_, C_, nsg, _scope_index(fr.th, nsg), line)
        ty, esz = TYPES[dt], SIZE[dt]
        sp = desc.sh if exact else approx_shadow(desc.sh)
        store = R[regs[8]]
        for i, rc in enumerate(lay):
            a = _addr(desc, _index(rc, trans), line)
            if load:
                v, s = (0.0 if dt in ROUND else 0, sp) if a is None else _ld(M, fr, a, sp, ty, line)
                _st(M, fr, store + i * esz, S[regs[8]], ty, v, s, line)
            elif a is not None:
                v, s = _ld(M, fr, store + i * esz, S[regs[8]], ty, line)
                _st(M, fr, a, sp, ty, v, s, line)
    return f


# =========================================================================== run

def _parse_run(name):
    """[(kind, element type)] of left, right, destination, and whether it is the _v2 form;
    kind is 'dv' / 'tg' (tensor) or 'ct' (cooperative tensor). None for other forms."""
    m = re.fullmatch(r"__tensorops_impl_matmul2d_op_run_cooperative_(.+?)(_v2)?", name)
    if not m:
        return None
    toks = m.group(1).split("_")
    ops = []
    while toks and len(ops) < 3:
        kind = toks.pop(0) if toks[0] in ("dv", "tg") and len(ops) < 2 else "ct"
        if not toks or toks[0] not in NAME_DTYPE:
            return None
        ops.append((kind, NAME_DTYPE[toks.pop(0)]))
    if toks or len(ops) != 3 or ops[2][0] != "ct":
        return None
    return ops, bool(m.group(2))


def _run(C, ins, name):
    """`run` of a matmul2d with a cooperative destination. The launch contract is checked
    first: the last argument is N * the SIMD width for
    execution_simdgroups<N> (`shl (air.get_simdgroup_size), log2 N`), and threadgroups that do
    not hold N SIMD-groups are undefined behaviour (MPPTensorOpsMatMul2d.h, "Note on scope of
    operation"); N = 1 is also execution_simdgroup, which any threadgroup size may use. Then
    every thread of the scope must reach the same run (uniform entry, `_uniform`)."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line
    parsed = _parse_run(name)
    slots = ops = v2 = None
    if parsed is not None:
        ops, v2 = parsed
        slots, i = [], 1               # argument index of each operand's pointer
        for kind, _ in ops:
            slots.append(i)
            i += 1 + (0 if kind == "ct" else 6 if v2 else 1)
        if i + 1 != len(regs):
            slots = None
    impl = _run_impl(M, regs, ops, slots, v2, line) if slots else None
    return _collective(C, ins, name, impl, -1, False)


def _collective(C, ins, name, impl, n_arg, whole):
    """A tensor-operation run as a collective of its execution scope; argument n_arg is the
    scope's thread count (N * the SIMD width for execution_simdgroups<N>). whole: the scope
    must be the whole threadgroup (convolution2d)."""
    from airlean.dispatch import DEFINITE, SUSPECT
    M = C.M
    regs = _regs(C, ins)
    line = ins.line
    tpt = (list(M.d.threads_per_threadgroup) + [1, 1, 1])[:3]
    ntg = tpt[0] * tpt[1] * tpt[2]
    sgs = -(-ntg // SIMD)
    site = (C.fn.name, line)

    def f(fr):
        n, sh = fr.R[regs[n_arg]], fr.S[regs[n_arg]]
        if n > SIMD and n % SIMD == 0 and n // SIMD != sgs:
            M.add_finding(
                "launch-limit", SUSPECT if sh else DEFINITE, line,
                f"tensor operation built for execution_simdgroups<{n // SIMD}> runs in "
                f"threadgroups of {sgs} SIMD-groups ({'x'.join(map(str, tpt))} threads): "
                f"undefined behaviour (MetalPerformancePrimitives: the SIMD-groups dispatched "
                f"must match the operation's execution scope)", th=fr.th.wit,
                details={"source": "tensor-op", "scope_simdgroups": n // SIMD,
                         "launch_simdgroups": sgs, "tpt": tpt}, rule="tensor-op-scope")
            _stop(M, f"{name} in a threadgroup that does not match its scope (line {line})")
        if impl is None:
            M.stop_unsupported(f"intrinsic {name} (line {line})")
        if (n <= 0 or n % SIMD or ntg % SIMD or (n > SIMD and len(fr.th.tgs.threads) != n)
                or (whole and n != ntg)):
            _stop(M, f"run with a scope of {n} threads in a threadgroup of {ntg} (line {line})")
        th = fr.th
        th.wait = ("coll" if n == SIMD and not whole else "tgcoll", site,
                   (fr.blk.fn.rpo.get(fr.blk, 0), line), th.pt, line, impl,
                   [fr.R[r] for r in regs], [fr.S[r] for r in regs], -1, fr)
        return YIELD
    if impl is None:
        M.unsupported_sites.append(f"intrinsic {name}")
    return f


def _uniform(M, tgs, ls, whole, line):
    """Every thread of the execution scope must enter the run together
    (MPPTensorOpsMatMul2d.h): the scope is the SIMD-group of the waiting lanes, or the whole
    threadgroup. A thread of the scope waiting elsewhere is barrier-divergence (DEFINITE on
    untainted paths); one that has returned is SUSPECT, as for barriers. Either stops the
    launch: what the hardware computes then is not known."""
    from airlean.dispatch import SUSPECT
    scope = [t for t in tgs.threads if whole or t.sg == ls[0].sg]
    if len(ls) == len(scope):
        return
    here = {id(t) for t in ls}
    out = [t for t in scope if id(t) not in here]
    away = [t for t in out if not t.exited]
    if any(t.wait[0] == "spin" for t in away):
        _stop(M, f"run while a thread of its scope spin-waits (line {line})")
    tier = M.tier(any(t.pt for t in scope)) if away else SUSPECT
    o = (away or out)[0]
    where = f"waits at line {o.wait[4]}" if away else "has returned"
    M.add_finding(
        "barrier-divergence", tier, line,
        f"{len(ls)} of the {len(scope)} threads of a tensor operation's execution scope "
        f"enter the run at line {line}; thread {o.wit[1]} {where}: undefined behaviour "
        f"(MetalPerformancePrimitives: every thread of the scope must enter the run)",
        th=ls[0].wit, other=o.wit,
        details={"scope_threads": len(scope), "entered": len(ls), "exited": len(out) - len(away)},
        rule="tensor-op-uniform")
    _stop(M, f"run entered by part of its execution scope (line {line})")


def _run_impl(M, regs, ops, slots, v2, line):
    (lk, lt), (rk, rt), (_, dt) = ops
    exact_types = (lt, rt, dt) in EXACT_TYPES

    def impl(M, tgs, ls):
        try:
            _do_run(M, tgs, ls)
        except _Stop as e:
            _stop(M, str(e))
        return None

    def operand(ls, which, kind, et, rows, cols, trans):
        """values [rows][cols] (np.ndarray) and {(row, col): shadow} of left / right."""
        vals = np.zeros((rows, cols), np.int64 if et not in ROUND else np.float64)
        shs = {}
        ty, esz = TYPES[et], SIZE[et]
        exact = True
        if kind == "ct":
            for t in ls:
                fr = t.wait[9]
                lay, ex = _layout_of(rows, cols, 1, t.lane, line)
                exact &= ex
                p, sp = t.wait[6][slots[which]], t.wait[7][slots[which]]
                for i, (r, c) in enumerate(lay):
                    v, s = _ld(M, fr, p + i * esz, sp, ty, line)
                    vals[r, c] = _value(v, et)
                    if s:
                        shs[r, c] = s
            return vals, shs, exact, None
        t0 = ls[0]
        fr = t0.wait[9]
        i = slots[which]
        if t0.wait[6][i + 1] != 2 or (v2 and tuple(_int(t0.wait[6][j]) for j in range(i + 2, i + 7))
                                      != (0, 0, 0, -1, -1)):
            raise _Stop(f"run with a tensor operand of descriptor kind {t0.wait[6][i + 1]} or "
                        f"with scales or static extents (line {line})")
        descs = {read_desc(M, t.wait[9], t.wait[6][i], t.wait[7][i], line).key() for t in ls}
        desc = read_desc(M, fr, t0.wait[6][i], t0.wait[7][i], line)
        if len(descs) != 1 or desc.rank != 2 or desc.dtype != et:
            raise _Stop(f"run with tensor operands that differ across the scope, or of rank "
                        f"{desc.rank} / type {desc.dtype} (line {line})")
        for r in range(rows):
            for c in range(cols):
                a = _addr(desc, _index((r, c), trans), line)
                if a is not None:
                    v, s = _ld(M, fr, a, desc.sh, ty, line)
                    vals[r, c] = _value(v, et)
                    if s:
                        shs[r, c] = s
        return vals, shs, True, desc

    def _do_run(M, tgs, ls):
        t0 = ls[0]
        n = t0.wait[6][-1]
        nsg = n // SIMD
        _uniform(M, tgs, ls, nsg > 1, line)
        if len({t.wait[6][-1] for t in ls}) != 1 or (nsg > 1 and "ct" in (lk, rk)):
            raise _Stop(f"run with different scopes across threads, or cooperative inputs "
                        f"over {nsg} SIMD-groups (line {line})")
        fr0 = t0.wait[9]
        dp, dsp = t0.wait[6][0], t0.wait[7][0]
        md = []
        for off, ty in ((0, I32), (4, I32), (8, I32), (12, I8), (13, I8), (14, I8), (16, I32)):
            v, s = _ld(M, fr0, dp + off, dsp, ty, line)
            if s:
                raise _Stop(f"run with an unknown matmul2d descriptor (line {line})")
            md.append(v)
        m, n_, k = (_int(x) for x in md[:3])
        tl, tr, mode = md[3] & 1, md[4] & 1, md[6]
        if m <= 0 or n_ <= 0 or mode not in (0, 1):
            raise _Stop(f"matmul2d descriptor m, n, mode = {m}, {n_}, {mode} (line {line})")
        approx = not exact_types
        if k in DYNAMIC:
            if lk == "ct" and rk == "ct":
                raise _Stop(f"dynamic k with cooperative operands (line {line})")
            ka = kb = None
            if lk != "ct":
                d = read_desc(M, fr0, t0.wait[6][slots[0]], t0.wait[7][slots[0]], line)
                ka = max(0, d.ext[0] if not tl else d.ext[1])
            if rk != "ct":
                d = read_desc(M, fr0, t0.wait[6][slots[1]], t0.wait[7][slots[1]], line)
                kb = max(0, d.ext[1] if not tr else d.ext[0])
            k = ka if ka is not None else kb
            approx |= kb is not None and ka is not None and ka != kb
        if k <= 0:
            raise _Stop(f"matmul2d with k = {k} (line {line})")
        A, ash, ea, da = operand(ls, 0, lk, lt, m, k, tl)
        B, bsh, eb, db = operand(ls, 1, rk, rt, k, n_, tr)
        approx |= not (ea and eb)
        # destination: each thread's elements
        dty, desz = TYPES[dt], SIZE[dt]
        Cm = np.zeros((m, n_), np.int64 if dt not in ROUND else np.float64)
        csh = {}
        places = []
        for t in ls:
            lay, ex = _layout_of(m, n_, nsg, _scope_index(t, nsg), line)
            approx |= not ex
            p, sp = t.wait[6][slots[2]], t.wait[7][slots[2]]
            places.append((t, lay, p, sp))
            if mode == 1:
                for i, (r, c) in enumerate(lay):
                    v, s = _ld(M, t.wait[9], p + i * desz, sp, dty, line)
                    Cm[r, c] = _value(v, dt)
                    if s:
                        csh[r, c] = s
        out = _matmul(A, B, Cm, dt)
        # shadows: row r of A and column c of B reach (r, c); descriptor taint reaches all
        rsh, csh_b = [0] * m, [0] * n_
        for (r, _), s in ash.items():
            rsh[r] = comb(rsh[r], s)
        for (_, c), s in bsh.items():
            csh_b[c] = comb(csh_b[c], s)
        allsh = 1 if any(t.pt for t in ls) else 0       # entered on a tainted path
        for d in (da, db):
            if d is not None:
                allsh = comb(allsh, d.sh)
        for t, lay, p, sp in places:
            fr = t.wait[9]
            for i, (r, c) in enumerate(lay):
                s = comb(comb(comb(rsh[r], csh_b[c]), csh.get((r, c), 0)), allsh)
                if s.__class__ is tuple:
                    s = summarize(s)
                if approx:
                    s = approx_shadow(s)
                v = out[r][c]
                _st(M, fr, p + i * desz, sp, dty, v, s, line)
    return impl


def _flush(x):
    """fp32 denormals to signed zero."""
    return np.where(np.abs(x) < fp.FLT_MIN, np.copysign(0.0, x), x)


def fma32(a, b, c, ft=np.float32):
    """Correctly rounded fp32 (or `ft`: np.float16) a * b + c, elementwise (values of that
    format in float64 arrays): the product is exact in binary64, the sum is rounded to odd
    (TwoSum) and then to the format. NaN payloads are not canonical."""
    with np.errstate(invalid="ignore", over="ignore"):
        p = a * b
        s = p + c
        bb = s - p
        e = (p - (s - bb)) + (c - bb)
        fin = np.isfinite(s)
        inexact = fin & (e != 0)
        bits = s.view(np.int64) - (inexact & (np.signbit(e) != np.signbit(s)))
        bits = bits | inexact
        r = np.where(fin, bits.view(np.float64), s).astype(ft)
    return r.astype(np.float64)


def _tiny(a, b, c):
    """Is the exact a * b + c (fp32 values, flushed) of magnitude below 2^-126? The product is
    exact in binary64; s + e is the exact sum (TwoSum)."""
    with np.errstate(invalid="ignore", over="ignore"):
        p = a * b
        s = p + c
        bb = s - p
        e = (p - (s - bb)) + (c - bb)
    return np.isfinite(s) & ((np.abs(s) < fp.FLT_MIN) | (
        (np.abs(s) == fp.FLT_MIN) & (e != 0) & (np.signbit(e) != np.signbit(s))))


def fma32z(a, b, c):
    """fma32 with FTZ as the GPU computes it: a result whose exact value is below 2^-126 is a
    zero of its sign, also where rounding would give 2^-126 (fp.rz32), other denormals flushed."""
    r = _flush(fma32(a, b, c))
    with np.errstate(invalid="ignore", over="ignore"):
        return np.where(_tiny(a, b, c), np.copysign(0.0, a * b + c), r)


def mma8(A, B, C, half, ftz):
    """D = C + A @ B for 8x8 matrices (row-major lists of 64 floats), each element a chain of
    fused multiply-adds (fp.fma_round) over k ascending, rounded to fp32 (half: to half) every
    step, inputs and every step flushed with `ftz`; NaN results canonical. A list of 64.
    MEASURED (docs/apple-gpu.md 4.17): an fp32 step whose exact value is below 2^-126 gives a
    zero, also where rounding would give 2^-126."""
    a, b, acc = (np.array(x, np.float64).reshape(8, 8) for x in (A, B, C))
    if ftz:
        a, b, acc = _flush(a), _flush(b), _flush(acc)
    ft = np.float16 if half else np.float32
    for k in range(8):
        ak, bk = a[:, k:k + 1], b[k:k + 1, :]
        if ftz and not half:
            acc = fma32z(ak, bk, acc)
        else:
            r = fma32(ak, bk, acc, ft)
            acc = _flush(r) if ftz else r
    return np.where(acc != acc, fp.NAN, acc).ravel().tolist()


def _matmul(A, B, Cm, dt):
    """The destination values (list of rows) of acc = C (or 0) + A @ B as the GPU computes it."""
    if dt not in ROUND:
        acc = (Cm + A @ B) & 0xFFFFFFFF
        return acc.tolist()
    acc = _flush(Cm.astype(np.float32).astype(np.float64))
    a = _flush(A.astype(np.float32).astype(np.float64))
    b = _flush(B.astype(np.float32).astype(np.float64))
    for k in range(a.shape[1]):
        acc = fma32z(a[:, k:k + 1], b[k:k + 1, :], acc)
    rnd = ROUND[dt]
    return [[rnd(float(x)) for x in row] for row in acc]


# =========================================================================== convolution2d
# MEASURED on M4 Pro (tests/sem/test_sem_conv.py, docs/apple-gpu.md 7). Tensors are NHWC
# activations (index (c, x, y, n)), HWIO weights ((o, i, kx, ky)) and an NHWO destination
# ((o, x, y, n)). Output (n, y, x, o) sums over the taps ky < KY, kx < KX, c < C in that order
# (sequential fp32 FMA as matmul2d) activation (n, y * stride_y + ky * dil_y + off_y - KY / 2 *
# dil_y, ...) times weight (ky, kx, c, o), where off is set_offsets(). An activation element
# outside min(source dimension, extent) in x, y and c counts as 0 and is not read (its weight
# still is: 0 * inf is NaN); every batch n < N is read (_act_addr). Weights are read whatever
# their extents in ky, kx and i; o outside the weight extent counts as 0.

CONV_FIELDS = tuple((4 * i, I32) for i in range(17)) + ((68, I8), (72, I32))


class Conv:
    """A convolution2d_descriptor (76 bytes): destination (O, W, H, N) and source (C, W, H, N)
    dimensions (a negative one is dynamic: the tensor's extent), kernel, strides and
    dilations (x, y), mode (1 multiply_accumulate)."""
    __slots__ = ("dst", "src", "k", "st", "dl", "mode")

    def key(self):
        return tuple(self.dst + self.src + self.k + self.st + self.dl) + (self.mode,)


def read_conv(M, fr, p, sp, line):
    v = []
    for off, ty in CONV_FIELDS:
        x, s = _ld(M, fr, p + off, sp, ty, line)
        if s:
            raise _Stop(f"convolution2d with an unknown descriptor (line {line})")
        v.append(_int(x, 8 if ty is I8 else 32))
    c = Conv()
    c.dst, c.src, c.k, c.st, c.dl, c.mode = v[0:4], v[4:8], v[8:10], v[12:14], v[14:16], v[18]
    if v[10] or v[11] or v[16] != 1 or c.mode not in (0, 1) or min(c.dst + c.k + c.st + c.dl) <= 0:
        raise _Stop(f"convolution2d descriptor {v} (line {line})")
    return c


@lru_cache(maxsize=1024)
def conv_layout(O, W, H, N, nsg, t):
    """(o, x, y, n, valid) of each element of thread t (index in the threadgroup) of the
    cooperative destination of an (O, W, H, N) convolution over nsg SIMD-groups, MEASURED on
    544 shape and SIMD-group combinations. The spatial positions form 8-position blocks of
    pw x ph pixels (pw the largest power of two <= min(W, 8)), each the rows of a simdgroup_matrix
    fragment whose columns are 8 output channels. The SIMD-groups form a gx x gy grid over the
    blocks; each walks tiles of 2 x min(2, rows) blocks (or 1 x min(4, its rows) when it has
    one block column), tiles dealt round-robin to the grid, x fastest, then batches. Positions
    and channels past (O, W, H) are invalid elements. None when nsg is not a power of two."""
    if nsg & (nsg - 1) or t >= nsg * SIMD:
        return None
    def cdiv(a, b):
        return -(-a // b)
    pw = 1 << (min(W, 8).bit_length() - 1)
    ph = 8 // pw
    bx, by = cdiv(W, pw), cdiv(H, ph)
    gx = min(nsg, bx)
    gy = min(nsg // gx, by)
    gx = cdiv(nsg, gy)
    sx, sy = divmod(t // SIMD, gy)
    cx, cy = cdiv(bx, gx), cdiv(by, gy)
    tx, ty = (2, min(2, by)) if cx >= 2 else (1, min(4, cy))
    nxt, nyt = cdiv(cdiv(bx, tx), gx), cdiv(cdiv(by, ty), gy)
    r, c = _frag(t % SIMD)
    out = []
    for n in range(N):
        for ky in range(nyt):
            for kx in range(nxt):
                for yy in range(ty):
                    for xx in range(tx):
                        x = ((kx * gx + sx) * tx + xx) * pw + r % pw
                        y = ((ky * gy + sy) * ty + yy) * ph + r // pw
                        for o in range(c, cdiv(O, 8) * 8, 8):
                            for j in (0, 1):
                                out.append((o + j, x, y, n, x < W and y < H and o + j < O))
    return tuple(out)


@lru_cache(maxsize=256)
def conv_sg_kinds(O, W, H, N, nsg):
    """For each SIMD-group of the layout, whether its positions are all inside W x H ("in"),
    all outside ("out") or both ("mixed"). MEASURED: a run into a tensor writes past W and H
    from a "mixed" SIMD-group, and a cooperative store writes past the tensor from an "out"
    one (docs/apple-gpu.md 7); neither is modelled."""
    kinds = []
    for sg in range(nsg):
        inside = {x < W and y < H for t in range(sg * SIMD, (sg + 1) * SIMD)
                  for _, x, y, _, _ in conv_layout(O, W, H, N, nsg, t)}
        kinds.append("mixed" if len(inside) > 1 else "in" if True in inside else "out")
    return frozenset(kinds)


def _conv_layout_of(cv, threads, t, line, bad=None):
    """Thread t's conv_layout; stops when the layout is not known or a SIMD-group is of kind
    `bad`."""
    O, W, H, N = cv.dst
    lay = conv_layout(O, W, H, N, threads // SIMD, t) if threads % SIMD == 0 else None
    if lay is None or bad in conv_sg_kinds(O, W, H, N, threads // SIMD):
        raise _Stop(f"convolution2d destination {cv.dst} over {threads} threads (line {line})")
    return lay


def _conv_edge(M, th, line, what):
    """A convolution2d form that writes outside its destination tensor at addresses not
    modelled (MEASURED on Apple's tensor ops):
    a SUSPECT oob-write (Apple code), then the launch stops."""
    from airlean.dispatch import SUSPECT
    M.add_finding(
        "oob-write", SUSPECT, line,
        f"convolution2d {what}: MetalPerformancePrimitives writes outside the destination "
        f"tensor there (MEASURED on macOS 27.2) and can overwrite valid outputs", th=th.wit,
        details={"apple_mpp": "convolution2d writes outside its destination"})
    raise _Stop(f"convolution2d {what} (line {line})")


def _conv_make(C, ins, name, d):
    n = len(ins.args)
    if name.startswith(CONV + "run_"):
        return _conv_run(C, ins, name)
    m = re.fullmatch(CONV + r"cooperative_destination_tensor_(load|store)_(dv|tg)_([a-z0-9]+)",
                     name)
    if m and m.group(3) in NAME_DTYPE and n == (9 if m.group(1) == "load" else 8):
        return _wrap(C, ins, _conv_load_store(C, ins, m.group(1) == "load",
                                              NAME_DTYPE[m.group(3)]))
    helpers = {"data_size": 5, "tensor_init": 6, "tensor_num_elements": 6, "tensor_elements": 4,
               "tensor_get_coordinate": 10, "tensor_is_valid_element": 8, "tensor_destory": 3,
               "tensor_copy": 7, "tensor_move": 7}
    rest = name[len(CONV_CT):] if name.startswith(CONV_CT) else None
    if helpers.get(rest) != n:
        return None
    return _wrap(C, ins, _conv_helper(C, ins, rest, d))


def _conv_helper(C, ins, what, d):
    """The cooperative destination helpers; the storage is an array of elements in the
    order of conv_layout. data_size (desc*, types, threads), init (storage*, desc*, types,
    threads), num_elements (desc*, storage*, types, threads), elements (storage*, i16 index,
    type, threads; index 0xffff is the storage itself), get_coordinate (desc*, storage*, i16
    index, type, out*, coordinate type, types, threads), is_valid_element (desc*, storage*,
    i16 index, type, types, threads), destory, copy and move (dst*, src*, desc*, types,
    threads); types are destination, activation and weights element types."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        if what == "tensor_elements":
            dt = MPP_DTYPE.get(R[regs[2]])
            if dt is None:
                raise _Stop(f"cooperative destination element type {R[regs[2]]:#x} (line {line})")
            i = R[regs[1]] & 0xFFFF
            fr.R[d] = R[regs[0]] + (0 if i == 0xFFFF else i * SIZE[dt])
            fr.S[d] = comb(S[regs[0]], S[regs[1]])
            return
        if what == "tensor_destory":
            return
        di = {"data_size": 0, "tensor_init": 1, "tensor_copy": 2, "tensor_move": 2}.get(what, 0)
        cv = read_conv(M, fr, R[regs[di]], S[regs[di]], line)
        dt = MPP_DTYPE.get(R[regs[-4]])
        if dt not in ("f32", "f16", "bf16", "i32"):
            raise _Stop(f"cooperative destination element type {R[regs[-4]]:#x} (line {line})")
        lay = _conv_layout_of(cv, R[regs[-1]], fr.th.tidx, line)
        if what == "data_size":
            fr.R[d], fr.S[d] = len(lay) * SIZE[dt], 0
        elif what == "tensor_num_elements":
            fr.R[d], fr.S[d] = len(lay), 0
        elif what == "tensor_is_valid_element":
            i = R[regs[2]]
            fr.R[d] = int(i < len(lay) and lay[i][4])
            fr.S[d] = S[regs[2]]
        elif what == "tensor_get_coordinate":
            ct = MPP_DTYPE.get(R[regs[5]])
            i = R[regs[2]]
            if ct not in ("i32", "u32", "i16", "u16") or i >= len(lay):
                raise _Stop(f"coordinate {i} of {len(lay)} as type {R[regs[5]]:#x} (line {line})")
            for j, x in enumerate(lay[i][:4]):
                _st(M, fr, R[regs[4]] + j * SIZE[ct], S[regs[4]], TYPES[ct], x, S[regs[2]], line)
        elif what in ("tensor_copy", "tensor_move"):
            ty, esz = TYPES[dt], SIZE[dt]
            for i in range(len(lay)):
                v, s = _ld(M, fr, R[regs[1]] + i * esz, S[regs[1]], ty, line)
                _st(M, fr, R[regs[0]] + i * esz, S[regs[0]], ty, v, s, line)
    return f


def _conv_load_store(C, ins, load, tdt):
    """load (desc*, storage*, source desc*, descriptor kind, rank, types, threads), store
    (desc*, storage*, destination desc*, kind, types, threads). Each thread moves its valid
    elements: outside the tensor's extents in o, x and y a load gives 0 and a store writes
    nothing; the batch extent is not checked; an invalid element loads 0 (MEASURED)."""
    M = C.M
    regs = _regs(C, ins)
    line = ins.line

    def f(fr):
        R, S = fr.R, fr.S
        cv = read_conv(M, fr, R[regs[0]], S[regs[0]], line)
        if R[regs[3]] != 2 or (load and R[regs[4]] != 4) or MPP_DTYPE.get(R[regs[-4]]) != tdt:
            raise _Stop(f"cooperative destination {'load' if load else 'store'} of kind "
                        f"{R[regs[3]]}, rank or element type not modelled (line {line})")
        desc = read_desc(M, fr, R[regs[2]], S[regs[2]], line)
        if desc.rank != 4 or desc.dtype != tdt:
            raise _Stop(f"cooperative destination {'load' if load else 'store'} with a rank "
                        f"{desc.rank} {desc.dtype} tensor (line {line})")
        lay = _conv_layout_of(cv, R[regs[-1]], fr.th.tidx, line, "out" if load else None)
        if not load and "out" in conv_sg_kinds(*cv.dst, R[regs[-1]] // SIMD):
            _conv_edge(M, fr.th, line, f"cooperative store over {R[regs[-1]] // SIMD} "
                                       f"SIMD-groups, some holding no position of {cv.dst}")
        ty, esz = TYPES[tdt], SIZE[tdt]
        p, sp = R[regs[1]], S[regs[1]]
        for i, (o, x, y, n, valid) in enumerate(lay):
            a = _addr(desc, (o, x, y, n), line, (3,)) if valid else None
            if load:
                v, s = 0.0 if tdt in ROUND else 0, desc.sh
                if a is not None:
                    v, s = _ld(M, fr, a, desc.sh, ty, line)
                _st(M, fr, p + i * esz, sp, ty, v, s, line)
            elif a is not None:
                v, s = _ld(M, fr, p + i * esz, sp, ty, line)
                _st(M, fr, a, desc.sh, ty, v, s, line)
    return f


def _conv_run(C, ins, name):
    """run (desc*, activation*, kind, weights*, kind, destination*[, kind], threads, int2
    offset*): cooperative destination storage, or a device / threadgroup tensor. A collective
    of the whole threadgroup (MPPTensorOpsConvolution2d.h: the only scope supported)."""
    m = re.fullmatch(CONV + r"run_(cooperative_)?(dv|tg)_([a-z0-9]+)_(dv|tg)_([a-z0-9]+)_"
                     r"((?:dv|tg)_)?([a-z0-9]+)", name)
    impl = None
    if (m and bool(m.group(1)) == (m.group(6) is None)
            and len(ins.args) == (8 if m.group(1) else 9)
            and all(t in NAME_DTYPE for t in m.group(3, 5, 7))):
        impl = _conv_impl(*(NAME_DTYPE[t] for t in m.group(3, 5, 7)), bool(m.group(1)), ins.line)
    return _collective(C, ins, name, impl, -2, True)


def _conv_impl(ta, tw, td, coop, line):
    exact = (ta, tw, td) in CONV_EXACT
    ty, esz = TYPES[td], SIZE[td]

    def impl(M, tgs, ls):
        try:
            _do(M, tgs, ls)
        except _Stop as e:
            _stop(M, str(e))
        return None

    def operands(M, t):
        fr, R, S = t.wait[9], t.wait[6], t.wait[7]
        if R[2] != 2 or R[4] != 2 or (not coop and R[6] != 2):
            raise _Stop(f"convolution2d with tensor descriptor kinds {R[2]}, {R[4]} (line {line})")
        cv = read_conv(M, fr, R[0], S[0], line)
        off, sh = [], 0
        for i in (0, 1):
            v, s = _ld(M, fr, R[-1] + 4 * i, S[-1], I32, line)
            off.append(_int(v))
            sh = comb(sh, s)
        ds = [read_desc(M, fr, R[i], S[i], line) for i in ((1, 3) if coop else (1, 3, 5))]
        return cv, off, ds, summarize(sh)

    def _do(M, tgs, ls):
        _uniform(M, tgs, ls, True, line)
        cv, off, ds, osh = operands(M, ls[0])
        k0 = (cv.key(), off, [d.key() for d in ds])
        for t in ls[1:]:
            c1, o1, d1, _ = operands(M, t)
            if (c1.key(), o1, [d.key() for d in d1]) != k0:
                raise _Stop(f"convolution2d with operands that differ across the threadgroup "
                            f"(line {line})")
        act, wt = ds[0], ds[1]
        if act.rank != 4 or wt.rank != 4 or (act.dtype, wt.dtype) != (ta, tw):
            raise _Stop(f"convolution2d with {act.dtype} / {wt.dtype} tensors of rank "
                        f"{act.rank} / {wt.rank} (line {line})")
        O, W, H, N = cv.dst
        fr0 = ls[0].wait[9]
        sh = comb(osh, 1 if any(t.pt for t in ls) else 0)
        cvals, places = {}, []          # accumulator inputs, (thread, element, (n, y, x, o))
        if coop:
            nb, ob = N, O
            for t in ls:
                p, sp = t.wait[6][5], t.wait[7][5]
                for i, (o, x, y, n, valid) in enumerate(_conv_layout_of(cv, len(ls), t.tidx, line)):
                    places.append((t, p + i * esz, sp, (n, y, x, o) if valid else None))
        else:
            dst = ds[2]
            _conv_layout_of(cv, len(ls), 0, line)
            if dst.rank != 4 or dst.dtype != td:
                raise _Stop(f"convolution2d into a rank {dst.rank} {dst.dtype} tensor "
                            f"(line {line})")
            if "mixed" in conv_sg_kinds(*cv.dst, len(ls) // SIMD):
                _conv_edge(M, ls[0], line, f"run into a tensor: tiles of {len(ls) // SIMD} "
                                           f"SIMD-groups straddle the edge of {cv.dst}")
            if any(map(int.__lt__, dst.ext[1:], cv.dst[1:])):
                _conv_edge(M, ls[0], line, f"run into a tensor of extents {dst.ext} for "
                                           f"dimensions {cv.dst}")
            nb, ob = N, min(O, dst.ext[0])
            for n in range(nb):
                for y in range(H):
                    for x in range(W):
                        for o in range(ob):
                            places.append((ls[0], _addr(dst, (o, x, y, n), line), dst.sh,
                                           (n, y, x, o)))
        if cv.mode == 1:
            for t, a, sp, idx in places:
                if idx is not None:
                    v, s = _ld(M, t.wait[9], a, sp, ty, line)
                    cvals[idx] = _value(v, td)
                    sh = comb(sh, s)
        out, s = _conv_sum(M, fr0, cv, off, act, wt, nb, ob, cvals, coop, td, line)
        sh = summarize(comb(sh, s))
        if not exact:
            sh = approx_shadow(sh)
        for t, a, sp, idx in places:
            if idx is None:
                _st(M, t.wait[9], a, sp, ty, 0.0 if td in ROUND else 0, approx_shadow(sh), line)
            else:
                _st(M, t.wait[9], a, sp, ty, out[idx], sh, line)
    return impl


def _act_addr(act, idx, line):
    """Address of activation element idx; a batch past the extent is read from the element
    after the tensor's last one (MEASURED: every such batch from there)."""
    if idx[3] < act.ext[3]:
        return _addr(act, idx, line)
    end = sum((e - 1) * st for e, st in zip(act.ext, act.strides)) + 1
    return _addr(act, idx[:3] + (0,), line) + end * SIZE[act.dtype]


def _conv_sum(M, fr, cv, off, act, wt, nb, ob, cvals, coop, td, line):
    """{(n, y, x, o): value as stored} for n < nb, o < ob over the destination's W x H, and the
    combined shadow of every input read. The accumulator starts from cvals for a cooperative
    destination; a tensor destination adds cvals to the sum in fp32 at the end (MEASURED)."""
    O, W, H, N = cv.dst
    SC, SW, SH, _ = cv.src
    if min(act.ext) <= 0:
        raise _Stop(f"convolution2d with an empty tensor (line {line})")
    KX, KY = cv.k
    lim = [e if s < 0 else min(s, e) for s, e in zip((SC, SW, SH), act.ext)]
    cb = lim[0]
    if nb * H * W * max(ob, 1) * KX * KY * max(cb, 1) > 1 << 26:
        raise _Stop(f"convolution2d of {cv.dst} over {KX} x {KY} x {cb} taps: too large to "
                    f"model (line {line})")
    integer = td not in ROUND
    sh = comb(act.sh, wt.sh)
    # activation rows and columns each tap reaches (-1: outside, counts as 0)
    pos = []
    for k, n_out, st, dl, o_, b in ((KY, H, cv.st[1], cv.dl[1], off[1], lim[2]),
                                    (KX, W, cv.st[0], cv.dl[0], off[0], lim[1])):
        idx = [[y * st + kk * dl + o_ - k // 2 * dl for y in range(n_out)] for kk in range(k)]
        used = sorted({v for row in idx for v in row if 0 <= v < b})
        at = {v: i for i, v in enumerate(used)}
        pos.append((used, np.array([[at.get(v, -1) for v in row] for row in idx], np.int64)))
    (ys, yi), (xs, xi) = pos
    vt = np.int64 if integer else np.float64
    A = np.zeros((nb, len(ys) + 1, len(xs) + 1, max(cb, 0)), vt)   # last row / column: 0
    aty, ats = TYPES[act.dtype], act.dtype
    for n in range(nb):
        for i, y in enumerate(ys):
            for j, x in enumerate(xs):
                for c in range(cb):
                    v, s = _ld(M, fr, _act_addr(act, (c, x, y, n), line), act.sh, aty, line)
                    A[n, i, j, c] = _value(v, ats)
                    if s:
                        sh = comb(sh, s)
    Wv = np.zeros((KY, KX, max(cb, 0), ob), vt)
    wty = TYPES[wt.dtype]
    for ky in range(KY):
        for kx in range(KX):
            for c in range(cb):
                for o in range(min(ob, wt.ext[0])):
                    v, s = _ld(M, fr, _addr(wt, (o, c, kx, ky), line, (1, 2, 3)), wt.sh, wty,
                               line)
                    Wv[ky, kx, c, o] = _value(v, wt.dtype)
                    if s:
                        sh = comb(sh, s)
    acc = np.zeros((nb, H, W, ob), vt)
    if coop:
        for (n, y, x, o), v in cvals.items():
            acc[n, y, x, o] = v
    if not integer:
        A, Wv, acc = (_flush(a.astype(np.float32).astype(np.float64)) for a in (A, Wv, acc))
    for ky in range(KY):
        for kx in range(KX):
            patch = A[:, yi[ky]][:, :, xi[kx]]
            for c in range(cb):
                a, w = patch[..., c:c + 1], Wv[ky, kx, c][None, None, None, :]
                acc = acc + a * w if integer else fma32z(a, w, acc)
    if not coop and cvals:
        cm = np.zeros_like(acc)
        for (n, y, x, o), v in cvals.items():
            cm[n, y, x, o] = v
        acc = acc + cm if integer else fma32z(np.ones_like(acc), acc,
                                               _flush(cm.astype(np.float32).astype(np.float64)))
    if integer:
        acc = acc & 0xFFFFFFFF
        return {k: int(acc[k]) for k in np.ndindex(acc.shape)}, sh
    rnd = ROUND[td]
    return {k: rnd(float(acc[k])) for k in np.ndindex(acc.shape)}, sh
