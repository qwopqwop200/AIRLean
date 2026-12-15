"""Case specs and the case generator of the ggml Metal supports_op audit.

A case is one ggml op over source tensors with explicit types, shapes, memory layouts and fill
kinds. Its text form is what the C harness (`harness.cpp`) reads and what a repro command passes:

    OP[:p0,p1,...]|src0|src1|...     src = type:ne0xne1xne2xne3[:layout[:fill]]   or "-" (null)

Layouts (how the source tensor sits in memory; the logical shape is always ne):
    c    contiguous                     off  contiguous at a one-row offset into a larger tensor
    pad  rows padded (nb1 > row size)   p12  dims 1 and 2 swapped in memory (ggml_permute)
    p23  dims 2 and 3 swapped           s2   every other slice of dim 2 (strided view)
    t    dims 0 and 1 swapped (ggml_transpose; element stride != type size)
    cwhn dim 2 innermost (channels last: a permuted [ne2, ne0, ne1, ne3] tensor)
    cwhnk dim 3 innermost, then dims 2, 0, 1 (a permuted [ne3, ne2, ne0, ne1] tensor): the weights of
         a channels-last depthwise convolution as test-backend-ops lays them out; with a cwhn
         input they select its tiled kernels (both layouts are used only there)
    bD_N large stride: dim D (1..3) has a stride of N bytes, the other dims form a compact block
         inside each slice of dim D (a small view spread over a buffer of ~(ne_D - 1) * N bytes)
    oN   contiguous at a byte offset of N into a larger tensor
Only the elements of a bD_N / oN view are written (the rest of its base stays unmapped), so a
view spread over 4 GiB costs a few pages; its values are those of the same shape laid out "c".

Fill kinds: r uniform(-1, 1) (default), p positive, n negative, z zeros, m attention mask (0 or
-inf), u distinct values (no ties), d diagonally dominant, iN integers distinct within a row,
s position (index % ne0), gK small integers in [0, K), eN integers N-1-(r*7+c)%N (the
last rows of an N-row table), lN a mask with only the last N columns visible.

`generate()` enumerates op x dtype x layout x shape families plus size-boundary cases; part of
the boundaries is derived from the GGML_ASSERTs of the Metal backend sources
(`derive_assert_bounds`). The `launch-limit` family puts ops whose threads per threadgroup or
threadgroup memory come from a shape without a limit check at and just past the limit. The
`large-offset` family spreads one source over a 4 GiB buffer (bD_N / oN layouts) to find byte
offsets, element indices and pointer increments computed in 32 bits; every trigger is paired
with a control below 2^31 (`control_of`). The `predicate` family takes every contiguity
GGML_ASSERT on an op's source that the op's `supports_op` case does not imply
(`predicates_from_checkout`) and runs one case with that source in a layout that breaks it.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

LAYOUTS = ("c", "off", "pad", "p12", "p23", "s2", "t")
ROWS_CONTIG = ("c", "off", "pad", "p12", "p23", "s2")      # every layout with unit-stride rows
NONCONTIG_LAYOUTS = ("pad", "p12", "p23", "s2", "t", "cwhn", "cwhnk")
TYPE_SIZE = {"f32": 4, "f16": 2, "bf16": 2, "i32": 4, "i64": 8, "i16": 2, "i8": 1, "q8_0": 34, "q4_0": 18,
             "q4_1": 20, "q5_0": 22, "q5_1": 24, "iq4_nl": 18, "mxfp4": 17, "q2_K": 84, "q3_K": 110,
             "q4_K": 144, "q5_K": 176, "q6_K": 210}


def big_layout(layout: str):
    """('b', D, N) for bD_N, ('o', 0, N) for oN, else None."""
    m = re.fullmatch(r"b([123])_(\d+)", layout)
    if m:
        return ("b", int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r"o(\d+)", layout)
    if m:
        return ("o", 0, int(m.group(1)))
    return None


def is_noncontig(layout: str) -> bool:
    big = big_layout(layout)
    return layout in NONCONTIG_LAYOUTS or (big is not None and big[0] == "b")


BLOCK = {"q4_0": 32, "q4_1": 32, "q5_0": 32, "q5_1": 32, "q8_0": 32, "iq4_nl": 32, "mxfp4": 32,
         "q2_K": 256, "q3_K": 256, "q4_K": 256, "q5_K": 256, "q6_K": 256}
FLOAT_TYPES = ("f32", "f16", "bf16")


@dataclass(frozen=True)
class Src:
    type: str
    ne: tuple
    layout: str = "c"
    fill: str = "r"

    def __post_init__(self):
        ne = tuple(int(x) for x in self.ne) + (1,) * (4 - len(self.ne))
        object.__setattr__(self, "ne", ne[:4])

    def text(self) -> str:
        s = f"{self.type}:{'x'.join(str(x) for x in self.ne)}:{self.layout}"
        return s + (f":{self.fill}" if self.fill != "r" else "")

    @property
    def nelements(self) -> int:
        n = 1
        for x in self.ne:
            n *= x
        return n


def _fmt_param(p) -> str:
    if isinstance(p, float):
        return repr(p)
    return str(p)


@dataclass(frozen=True)
class Case:
    op: str
    srcs: tuple
    params: tuple = ()
    family: str = ""
    note: str = ""            # free text (boundary origin, ...), not part of the spec

    def spec(self) -> str:
        head = self.op + (":" + ",".join(_fmt_param(p) for p in self.params) if self.params else "")
        return "|".join([head] + [s.text() if s is not None else "-" for s in self.srcs])

    def layout_class(self) -> str:
        """Coarse layout class for deduplication: 'contig' or e.g. 'src0:nc+src1:nc'."""
        nc = [f"src{i}:nc" for i, s in enumerate(self.srcs)
              if s is not None and is_noncontig(s.layout)]
        return "+".join(nc) if nc else "contig"

    def nbytes_estimate(self) -> int:
        """Rough input bytes (f32-equivalent, x2 for strided allocations)."""
        return sum(s.nelements * 4 * (2 if s.layout in ("s2", "pad") else 1)
                   for s in self.srcs if s is not None)


def parse_spec(text: str) -> Case:
    """Inverse of Case.spec() (family/note are lost)."""
    parts = text.split("|")
    head = parts[0].split(":", 1)
    params = tuple(_parse_param(p) for p in head[1].split(",")) if len(head) > 1 and head[1] else ()
    srcs = []
    for p in parts[1:]:
        if p == "-":
            srcs.append(None)
            continue
        f = p.split(":")
        ne = tuple(int(x) for x in f[1].split("x"))
        srcs.append(Src(f[0], ne, f[2] if len(f) > 2 and f[2] else "c",
                        f[3] if len(f) > 3 and f[3] else "r"))
    return Case(head[0], tuple(srcs), params)


def _parse_param(p: str):
    try:
        return int(p)
    except ValueError:
        pass
    try:
        return float(p)
    except ValueError:
        return p


def layouts_for(type_: str, allowed=LAYOUTS) -> tuple:
    """Layouts valid for a type: block-quantised types cannot be transposed (t)."""
    return tuple(L for L in allowed if not (L == "t" and type_ in BLOCK))


# ------------------------------------------------------------------ assert-derived boundaries

@dataclass(frozen=True)
class AssertBound:
    file: str
    line: int
    func: str
    op: str          # GGML op name the function belongs to ("" if unknown)
    var: str         # e.g. ne01, ne12, src1.ne2
    cmp: str         # <, <=
    limit: int       # largest value that passes
    expr: str


_NAMED = {"INT16_MAX": 32767, "UINT16_MAX": 65535, "INT32_MAX": 2**31 - 1, "UINT32_MAX": 2**32 - 1,
          "(1u << 31)": 2**31, "(1LL << 31)": 2**31, "(1ull << 32)": 2**32, "nth*nth": 1024 * 1024}

# function-name fragment -> GGML op
_FUNC_OPS = [("mul_mat_id", "MUL_MAT_ID"), ("mul_mm_id", "MUL_MAT_ID"), ("mul_mv_id", "MUL_MAT_ID"),
             ("mul_mat", "MUL_MAT"), ("mul_mm", "MUL_MAT"), ("mul_mv", "MUL_MAT"),
             ("flash_attn_ext", "FLASH_ATTN_EXT"), ("cumsum", "CUMSUM"), ("count_equal", "COUNT_EQUAL"),
             ("soft_max", "SOFT_MAX"), ("argsort", "ARGSORT"), ("top_k", "TOP_K"), ("rope", "ROPE"),
             ("rwkv_wkv6", "RWKV_WKV6"), ("rwkv_wkv7", "RWKV_WKV7"), ("ssm_conv", "SSM_CONV"),
             ("ssm_scan", "SSM_SCAN"), ("get_rows", "GET_ROWS"), ("set_rows", "SET_ROWS"),
             ("sum_rows", "SUM_ROWS"), ("norm", "NORM"), ("pool_2d", "POOL_2D"), ("pool_1d", "POOL_1D"),
             ("conv_transpose_1d", "CONV_TRANSPOSE_1D"), ("conv_transpose_2d", "CONV_TRANSPOSE_2D"),
             ("im2col", "IM2COL"), ("argmax", "ARGMAX"), ("concat", "CONCAT"), ("cpy", "CPY")]

_FUNC_RE = re.compile(r"^[A-Za-z_][\w\s\*:<>,]*?\b(ggml_metal_\w+)\s*\(")
_ASSERT_RE = re.compile(r"GGML_ASSERT\((.*)\);")
_CMP_RE = re.compile(r"^\s*(?:\(\s*u?int\d*_t\s*\))?\s*([A-Za-z_][\w\[\]\->\.()*]*?)\s*(<=|<)\s*(.+?)\s*$")


def _op_of_func(func: str) -> str:
    for frag, op in _FUNC_OPS:
        if frag in func:
            return op
    return ""


def _limit(rhs: str):
    rhs = rhs.strip()
    if rhs in _NAMED:
        return _NAMED[rhs]
    if re.fullmatch(r"\d+", rhs):
        return int(rhs)
    m = re.fullmatch(r"\(?\s*1(?:u|ll|ull|LL|ULL)?\s*<<\s*(\d+)\s*\)?", rhs)
    if m:
        return 1 << int(m.group(1))
    return None


def _norm_var(lhs: str) -> str:
    m = re.fullmatch(r"op->src\[(\d)\]->ne\[(\d)\]", lhs)
    if m:
        return f"ne{m.group(1)}{m.group(2)}"
    m = re.fullmatch(r"op->ne\[(\d)\]", lhs)
    if m:
        return f"ne{m.group(1)}"
    return lhs


def derive_assert_bounds(text: str, file: str = "") -> list:
    """Upper size limits asserted in a Metal backend source (ggml-metal-ops.cpp /
    ggml-metal-device.cpp): `GGML_ASSERT(x < N)` / `x <= N` with a numeric or named limit, split
    on `&&`, attributed to the enclosing ggml_metal_* function and its GGML op."""
    out = []
    func = ""
    for ln, line in enumerate(text.splitlines(), 1):
        m = _FUNC_RE.match(line)
        if m:
            func = m.group(1)
        if line.lstrip().startswith("//"):
            continue
        a = _ASSERT_RE.search(line)
        if not a:
            continue
        for part in a.group(1).split("&&"):
            c = _CMP_RE.match(part)
            if not c:
                continue
            lim = _limit(c.group(3))
            if lim is None:
                continue
            var = _norm_var(c.group(1))
            passing = lim - 1 if c.group(2) == "<" else lim
            out.append(AssertBound(file, ln, func, _op_of_func(func), var, c.group(2), passing,
                                   a.group(1).strip()))
    return out


def bounds_from_checkout(src: Path) -> list:
    d = Path(src) / "ggml" / "src" / "ggml-metal"
    out = []
    for name in ("ggml-metal-ops.cpp", "ggml-metal-device.cpp"):
        p = d / name
        if p.exists():
            out += derive_assert_bounds(p.read_text(errors="replace"), name)
    return out


# ------------------------------------------------------------------ assert predicates

# contiguity checks from strongest to weakest: ggml_is_contiguous_n(t, n) packs the dims above
# n, ggml_is_contiguous_rows only needs unit-stride rows
_CONTIG_LEVEL = {"ggml_is_contiguous": 0, "ggml_is_contiguous_0": 0, "ggml_is_contiguous_1": 1,
                 "ggml_is_contiguous_2": 2, "ggml_is_contiguous_rows": 3}
_PRED_RE = re.compile(r"(?<![!\w])(ggml_is_contiguous(?:_[012]|_rows)?)\(\s*op->src\[(\d)\]\s*\)")


@dataclass(frozen=True)
class AssertPredicate:
    """A contiguity GGML_ASSERT on a source of the op, in a ggml_metal_* function."""
    file: str
    line: int
    func: str
    op: str
    src: int
    pred: str


def derive_assert_predicates(text: str, file: str = "") -> list:
    """`GGML_ASSERT(ggml_is_contiguous*(op->src[i]))` (one part of an `&&`; parts with `||` are
    skipped), attributed to the enclosing ggml_metal_* function and its GGML op."""
    out, func = [], ""
    for ln, line in enumerate(text.splitlines(), 1):
        m = _FUNC_RE.match(line)
        if m:
            func = m.group(1)
        a = _ASSERT_RE.search(line)
        if not a or line.lstrip().startswith("//"):
            continue
        for part in a.group(1).split("&&"):
            if "||" in part:
                continue
            for pm in _PRED_RE.finditer(part):
                out.append(AssertPredicate(file, ln, func, _op_of_func(func), int(pm.group(2)), pm.group(1)))
    return out


def supports_op_cases(text: str) -> dict:
    """GGML op -> the source of its case in `ggml_metal_device_supports_op` (case labels that
    fall through share one body)."""
    i = text.find("bool ggml_metal_device_supports_op(")
    if i < 0:
        return {}
    out, labels, body = {}, [], []
    for line in text[i:].splitlines()[1:]:
        if line.startswith("}"):
            break
        m = re.match(r"\s*case GGML_OP_(\w+):\s*$", line)
        if m:
            if body:
                labels, body = [], []
            labels.append(m.group(1))
            continue
        body.append(line)
        for op in labels:
            out[op] = "\n".join(body)
    return out


def predicate_gaps(preds: list, supports: dict) -> list:
    """The assert predicates that the op's supports_op case does not imply (it checks no
    contiguity at least as strong on that source). Ops supports_op does not list are skipped."""
    out = []
    for p in preds:
        body = supports.get(p.op)
        if body is None:
            continue
        have = [_CONTIG_LEVEL[m.group(1)] for m in _PRED_RE.finditer(body) if int(m.group(2)) == p.src]
        if not any(h <= _CONTIG_LEVEL[p.pred] for h in have):
            out.append(p)
    return out


def predicates_from_checkout(src: Path) -> list:
    """predicate_gaps of a llama.cpp checkout."""
    d = Path(src) / "ggml" / "src" / "ggml-metal"
    preds = []
    for name in ("ggml-metal-ops.cpp", "ggml-metal-device.cpp"):
        p = d / name
        if p.exists():
            preds += derive_assert_predicates(p.read_text(errors="replace"), name)
    m = d / "ggml-metal-device.m"
    return predicate_gaps(preds, supports_op_cases(m.read_text(errors="replace")) if m.exists() else {})


# layouts that break a contiguity predicate: one that keeps unit-stride rows (the CPU backend
# often asserts those) where the predicate is stronger than contiguous rows, and the transpose
_BREAKS = {0: ("p12", "t"), 1: ("p12", "t"), 2: ("p23", "t"), 3: ("t",)}


def _predicate_cases(gaps: list, base: list) -> list:
    """For each gap, the first generated case of its op whose source is a contiguous tensor of a
    type that can be transposed, with that source in each layout of _BREAKS. Whether it is a
    bug is decided by the run: supports_op must accept the node and Metal must then abort."""
    out, done = [], set()
    for g in gaps:
        if (g.op, g.src, g.pred) in done:
            continue
        for c in base:
            s = c.srcs[g.src] if c.op == g.op and g.src < len(c.srcs) else None
            if s is not None and s.layout == "c" and "t" in layouts_for(s.type, LAYOUTS):
                for lay in _BREAKS[_CONTIG_LEVEL[g.pred]]:
                    srcs = list(c.srcs)
                    srcs[g.src] = Src(s.type, s.ne, lay, s.fill)
                    out.append(Case(c.op, tuple(srcs), c.params, family="predicate",
                                    note=f"{g.file}:{g.line} {g.pred}(op->src[{g.src}])"))
                done.add((g.op, g.src, g.pred))
                break
    return out


# ------------------------------------------------------------------ generator

UNARY_NAMES = ("abs", "sgn", "neg", "step", "tanh", "elu", "relu", "sigmoid", "gelu", "gelu_quick",
               "silu", "hardswish", "hardsigmoid", "exp", "gelu_erf", "softplus", "expm1", "floor",
               "ceil", "round", "trunc", "xielu")
GLU_NAMES = ("reglu", "geglu", "swiglu", "swiglu_oai", "geglu_erf", "geglu_quick")

SHAPES = ((7, 5, 3, 2), (64, 3, 2, 1), (1025, 2, 1, 1))

# op -> (params, fill, types, layouts, shape filter); layouts = None: every layout
# Ops whose ggml constructor asserts contiguity get ("c", "off") only.
_ROWWISE = {
    "SUM":        ((), "r", FLOAT_TYPES, None),
    "SUM_ROWS":   ((), "r", FLOAT_TYPES, None),
    "MEAN":       ((), "r", FLOAT_TYPES, None),
    "CUMSUM":     ((), "r", ("f32",), None),
    "ARGMAX":     ((), "u", ("f32", "f16"), None),
    "ARGSORT":    (("asc",), "u", ("f32", "f16"), None),
    "ARGSORT/d":  (("desc",), "u", ("f32",), None),
    "TOP_K":      ((3,), "u", ("f32", "f16"), None),
    "NORM":       ((1e-5,), "r", FLOAT_TYPES, None),
    "RMS_NORM":   ((1e-5,), "r", FLOAT_TYPES, None),
    "L2_NORM":    ((1e-5,), "r", FLOAT_TYPES, None),
    "GROUP_NORM": ((2, 1e-5), "r", ("f32",), None),
    "SOFT_MAX":   ((1.0, 0.0), "r", ("f32",), ("c", "off")),       # ggml_soft_max asserts contiguity
    "SCALE":      ((0.7, 0.1), "r", FLOAT_TYPES, ROWS_CONTIG),
    "CLAMP":      ((-0.3, 0.4), "r", ("f32", "f16"), None),
    "SQR":        ((), "r", ("f32", "f16"), None),
    "SQRT":       ((), "p", ("f32", "f16"), None),
    "LOG":        ((), "p", ("f32", "f16"), None),
    "SIN":        ((), "r", ("f32", "f16"), None),
    "COS":        ((), "r", ("f32", "f16"), None),
    "LEAKY_RELU": ((0.1,), "r", ("f32", "f16"), None),
    "FILL":       ((0.25,), "r", ("f32", "f16"), ("c", "off")),
    "PAD":        ((3, 2, 1, 0), "r", ("f32",), None),
    "PAD_REFLECT_1D": ((2, 3), "r", ("f32",), ("c", "off")),
    "ROLL":       ((1, -1, 0, 0), "r", ("f32", "f16"), ROWS_CONTIG),
    "CONT":       ((), "r", FLOAT_TYPES + ("q8_0", "q4_0", "i32"), None),
    "DUP":        ((), "r", FLOAT_TYPES + ("i32",), None),
    "POOL_1D":    (("avg", 3, 2, 1), "r", ("f32",), None),
    "POOL_2D":    (("max", 3, 3, 2, 2, 1, 1), "r", ("f32",), None),
    "POOL_2D/avg": (("avg", 2, 3, 1, 2, 0, 1), "r", ("f32",), None),
}


def _blk_ne0(t: str, want: int) -> int:
    b = BLOCK.get(t, 1)
    return ((want + b - 1) // b) * b


def _rowwise_cases() -> list:
    out = []
    for key, (params, fill, types, lays) in _ROWWISE.items():
        op = key.split("/")[0]
        for t in types:
            for sh in SHAPES:
                ne = (_blk_ne0(t, sh[0]),) + sh[1:]
                if op == "TOP_K" and ne[0] < 3:
                    continue
                if op == "ARGMAX":       # ggml_argmax takes a matrix
                    ne = (ne[0], ne[1], 1, 1)
                for L in layouts_for(t, lays or LAYOUTS):
                    out.append(Case(op, (Src(t, ne, L, fill),), params, family="rowwise"))
    # unary / glu
    # unary / glu inputs span [-150, 150] like test_unary / test_glu (f16 exp / expm1: [-10, 10]);
    # the CPU reference uses fp16 tables for some of them, whose error the tolerance is set for
    for name in UNARY_NAMES:
        for t in ("f32", "f16"):
            fill = "x" if t == "f16" and name in ("exp", "expm1") else "w"
            for sh in SHAPES[:2]:
                for L in ROWS_CONTIG:            # ggml_unary asserts contiguous rows
                    out.append(Case("UNARY", (Src(t, sh, L, fill),), (name,), family="unary"))
    for name in GLU_NAMES:
        for t in ("f32", "f16"):
            for sw in (0, 1):
                for L in ("c", "off", "pad"):   # ggml_glu asserts ggml_is_contiguous_1
                    out.append(Case("GLU", (Src(t, (8, 5, 3, 1), L, "w"),), (name, sw), family="glu"))
            for la in ("c", "off", "pad"):
                for lb in ("c", "off", "pad"):
                    out.append(Case("GLU_SPLIT", (Src(t, (8, 5, 3, 1), la, "w"), Src(t, (8, 5, 3, 1), lb, "w")),
                                    (name,), family="glu"))
    # shape-changing ops
    for L in ("c", "off"):   # ggml_tri / ggml_timestep_embedding need contiguous inputs
        for tri in (0, 3):
            out.append(Case("TRI", (Src("f32", (9, 9, 3, 1), L),), (tri,), family="misc"))
        for dim in (16, 15):
            out.append(Case("TIMESTEP_EMBEDDING", (Src("f32", (6, 1, 1, 1), L, "p"),), (dim, 10000), family="misc"))
    for L in LAYOUTS:
        for t in ("f32",):
            out.append(Case("REPEAT", (Src(t, (7, 5, 3, 1), L),), (14, 15, 3, 2), family="misc"))
            for mode in (0, 1, 2, 1 | 256):
                out.append(Case("UPSCALE", (Src(t, (7, 5, 3, 2), L),), (mode, 15, 8, 3, 2), family="misc"))
        for t in ("f32", "f16", "i32", "q8_0"):
            for dim in range(4):
                for lb in ("c", "pad", "p12"):
                    if t in BLOCK and dim == 0:
                        continue
                    ne = (_blk_ne0(t, 7), 5, 3, 2)
                    if L == "t" and t in BLOCK:
                        continue
                    out.append(Case("CONCAT", (Src(t, ne, L), Src(t, ne, lb)), (dim,), family="misc"))
        for t, dst in (("f32", "f16"), ("f32", "bf16"), ("f16", "f32"), ("f32", "q8_0"),
                       ("f32", "q4_0"), ("bf16", "f32"), ("f32", "i32"), ("i32", "f32"), ("f16", "f16")):
            if L == "t" and t in BLOCK:
                continue
            out.append(Case("CPY", (Src(t, (64, 5, 3, 2), L),), (dst,), family="cpy"))
    # DIAG: input [n, 1, m, k]; the row stride of the input matters
    for L in ("c", "off", "pad", "p12", "s2", "p23"):
        for ne in ((9, 1, 3, 1), (64, 1, 8, 2), (5, 1, 1, 3)):
            out.append(Case("DIAG", (Src("f32", ne, L),), family="misc"))
    return out


def _binary_cases() -> list:
    out = []
    a_ne = (7, 5, 3, 2)
    for op in ("ADD", "SUB", "MUL", "DIV"):
        for t in ("f32", "f16"):
            for b_ne in ((7, 5, 3, 2), (7, 1, 1, 1), (7, 5, 1, 2)):
                for la in ("c", "off", "pad", "p12", "t"):
                    for lb in ("c", "off", "pad", "p12", "t"):
                        fill = "p" if op == "DIV" else "r"
                        out.append(Case(op, (Src(t, a_ne, la), Src(t, b_ne, lb, fill)), family="binary"))
    for la in ("c", "pad", "p12", "t"):
        for lb in ("c", "pad", "p12", "t"):
            out.append(Case("SILU_BACK", (Src("f32", a_ne, la), Src("f32", a_ne, lb)), family="binary"))
            out.append(Case("COUNT_EQUAL", (Src("i32", (64, 3, 2, 1), la, "g3"),
                                            Src("i32", (64, 3, 2, 1), lb, "g3")), family="binary"))
    # ADD_ID: a [n_embd, n_used, n_tok], b [n_embd, n_expert], ids [n_used, n_tok]
    for la in ("c", "off", "pad", "p12"):
        for lb in ("c", "off", "pad"):
            out.append(Case("ADD_ID", (Src("f32", (16, 3, 4), la), Src("f32", (16, 5), lb),
                                       Src("i32", (3, 4), "c", "i5")), family="binary"))
    # ACC / SET: b written into a at an element offset, with a's row strides
    # (ggml_acc asserts a contiguous f32 a; the CPU SET needs a contiguous a and unit-stride b rows)
    for t in ("f32", "f16"):
        for la in ("c", "off"):
            for lb in ("c", "off", "pad", "p12", "t"):
                for off in (0, 2):
                    if t == "f32":
                        out.append(Case("ACC", (Src(t, (17, 7, 3, 2), la), Src(t, (10, 5, 3, 2), lb)), (off,),
                                        family="acc"))
                    if lb != "t":
                        out.append(Case("SET", (Src(t, (17, 7, 3, 2), la), Src(t, (10, 5, 3, 2), lb)), (off,),
                                        family="acc"))
    # SOFT_MAX with a mask (and ALiBi)
    for mt in ("f32", "f16"):
        for la in ("c", "off"):             # ggml_soft_max_ext asserts contiguous a and mask
            for lm in ("c", "off"):
                for mb in (0.0, 8.0):
                    for ne in ((33, 7, 4, 2), (1100, 3, 2, 1)):
                        out.append(Case("SOFT_MAX", (Src("f32", ne, la), Src(mt, (ne[0], ne[1], 1, 1), lm, "m")),
                                        (0.5, mb), family="softmax"))
    # GET_ROWS: a [n, rows, ne2, ne3], b [n_idx, ne2, ne3]
    for t in ("f32", "f16", "bf16", "q4_0", "q8_0", "q4_K", "i32"):
        n = _blk_ne0(t, 40)
        for la in layouts_for(t, ("c", "off", "pad", "p12", "t")):
            for lb in ("c", "pad", "t"):
                out.append(Case("GET_ROWS", (Src(t, (n, 9, 3, 1), la), Src("i32", (5, 3, 1, 1), lb, "i9")),
                                family="rows"))
    # SET_ROWS: dst a [n, rows, ne2, ne3], src b [n, n_idx, ne2, ne3], idx c [n_idx, ne2, ne3]
    for t in ("f32", "f16", "bf16", "q8_0", "q4_0", "iq4_nl"):
        n = _blk_ne0(t, 64)
        for lb in ("c", "off", "pad", "p12"):
            for it in ("i32", "i64"):
                for lc in ("c", "pad"):
                    out.append(Case("SET_ROWS", (Src(t, (n, 9, 3, 1), "c"), Src("f32", (n, 4, 3, 1), lb),
                                                 Src(it, (4, 3, 1, 1), lc, "i9")), family="rows"))
    return out


def _matmul_cases() -> list:
    out = []
    full = ("f32", "f16", "q8_0", "q4_0")
    other = ("bf16", "q4_1", "q5_0", "q5_1", "q4_K", "q5_K", "q6_K", "q2_K", "q3_K", "iq4_nl", "mxfp4")
    for t in full + other:
        K = 256 if t in BLOCK and BLOCK[t] == 256 else 64
        # ggml_mul_mat rejects a transposed src0; the CPU needs unit-stride src1 rows
        lays0 = ("c", "pad", "p12", "off") if t in full else ("c",)
        lays1 = ("c", "pad", "p12", "off") if t in full else ("c",)
        for N in (1, 5, 32):
            for (b0, b1) in (((1, 1), (1, 1)), ((2, 1), (6, 1)), ((1, 2), (3, 2))):
                for l0 in lays0:
                    for l1 in lays1:
                        out.append(Case("MUL_MAT", (Src(t, (K, 7, b0[0], b0[1]), l0),
                                                    Src("f32", (K, N, b1[0], b1[1]), l1)), family="mul_mat"))
                if t in ("f32", "f16"):     # f16 src1
                    out.append(Case("MUL_MAT", (Src(t, (K, 7, b0[0], b0[1])), Src("f16", (K, N, b1[0], b1[1]))),
                                    family="mul_mat"))
    # MUL_MAT_ID: as [K, M, n_expert], b [K, ne11, n_tok], ids [n_used, n_tok]
    for t in ("f32", "f16", "q4_0", "q8_0"):
        for n_exp, used_list in ((8, (1, 2, 3, 4, 5, 6, 7, 8)), (32, (9, 10, 11, 12, 16, 20, 22, 24, 32))):
            for n_used in used_list:
                for n_tok in (1, 4, 33):
                    for bcast in (True, False):
                        ne11 = 1 if bcast else n_used
                        out.append(Case("MUL_MAT_ID", (Src(t, (64, 16, n_exp)), Src("f32", (64, ne11, n_tok)),
                                                       Src("i32", (n_used, n_tok), "c", f"i{n_exp}")),
                                        family="mul_mat_id"))
        for l1 in ("pad", "p12"):
            for n_tok in (4, 33):
                out.append(Case("MUL_MAT_ID", (Src(t, (64, 16, 8)), Src("f32", (64, 4, n_tok), l1),
                                               Src("i32", (4, n_tok), "c", "i8")), family="mul_mat_id"))
        for n_exp in (256, 1024, 1025):   # n_expert vs the threadgroup size of the id map kernel
            for n_tok in (4, 33):
                out.append(Case("MUL_MAT_ID", (Src(t, (64, 4, n_exp)), Src("f32", (64, 1, n_tok)),
                                               Src("i32", (2, n_tok), "c", f"i{n_exp}")), family="mul_mat_id"))
        for K in (32, 96):   # small / odd K (mv path asserts ne00 >= nsg*nr0)
            for n_tok in (1, 33):
                out.append(Case("MUL_MAT_ID", (Src(t, (K, 16, 8)), Src("f32", (K, 2, n_tok)),
                                               Src("i32", (2, n_tok), "c", "i8")), family="mul_mat_id"))
    return out


def _conv_cases() -> list:
    out = []
    for ta in ("f32", "f16"):
        for la in ("c", "pad", "p12", "s2", "t"):
            for lb in ("c", "pad", "t"):
                for s0 in (1, 2):
                    out.append(Case("CONV_TRANSPOSE_1D", (Src(ta, (3, 4, 5), la), Src("f32", (11, 5), lb)),
                                    (s0, 0, 1), family="conv"))
        for la in ("c", "pad", "p12"):
            for lb in ("c", "pad", "p12"):
                out.append(Case("CONV_TRANSPOSE_2D", (Src(ta, (3, 3, 2, 3), la), Src("f32", (10, 9, 3, 1), lb)),
                                (2,), family="conv"))
                out.append(Case("CONV_2D", (Src(ta, (3, 3, 3, 4), la), Src("f32", (10, 9, 3, 2), lb)),
                                (1, 2, 1, 0, 1, 2), family="conv"))
                out.append(Case("CONV_2D_DW", (Src(ta, (3, 3, 1, 3), la), Src("f32", (10, 9, 3, 2), lb)),
                                (1, 1, 1, 1, 1, 1), family="conv"))
                out.append(Case("IM2COL", (Src(ta, (3, 3, 3, 4), la), Src("f32", (10, 9, 3, 2), lb)),
                                (1, 2, 1, 0, 1, 1, 1, "f16" if ta == "f16" else "f32"), family="conv"))
                out.append(Case("IM2COL", (Src(ta, (3, 3, 4), la), Src("f32", (10, 3, 2), lb)),
                                (2, 0, 1, 0, 1, 0, 0, "f32"), family="conv"))
        for t in ("f32", "f16", "bf16"):
            out.append(Case("COL2IM_1D", (Src(t, (12, 7)),), (2, 3, 1), family="conv"))
    for la in ("c", "pad", "p12"):          # bf16 depthwise kernels (b13171)
        for lb in ("c", "pad", "p12"):
            out.append(Case("CONV_2D_DW", (Src("bf16", (3, 3, 1, 3), la), Src("f32", (10, 9, 3, 2), lb)),
                            (1, 1, 1, 1, 1, 1), family="conv"))
    for ta in FLOAT_TYPES:                  # channels-last input: the tiled depthwise kernels
        out.append(Case("CONV_2D_DW", (Src(ta, (3, 3, 1, 3), "cwhnk"), Src("f32", (10, 9, 3, 2), "cwhn")),
                        (1, 1, 1, 1, 1, 1), family="conv"))
        out.append(Case("CONV_2D_DW", (Src(ta, (3, 2, 1, 260), "cwhnk"), Src("f32", (7, 5, 260, 2), "cwhn")),
                        (2, 1, 0, 1, 2, 1), family="conv"))
    return out


def _attn_cases() -> list:
    out = []
    # FLASH_ATTN_EXT: q [D, nq, nh, 1] f32; k [D, kv, nh_kv, 1]; v [Dv, kv, nh_kv, 1]; mask [kv, nq, 1, 1] f16
    for D in (64, 128, 80, 256):
        for kt in ("f16", "f32", "bf16", "q8_0", "q4_0"):
            if D == 80 and kt in BLOCK:
                continue
            for nq in (1, 7, 33):
                for kv in (32, 113):
                    for mask in (False, True):
                        for nh_kv in (4, 2):
                            if D in (80, 256) and (nh_kv == 2 or kv == 113):
                                continue
                            srcs = (Src("f32", (D, nq, 4, 1)), Src(kt, (D, kv, nh_kv, 1)), Src(kt, (D, kv, nh_kv, 1)),
                                    Src("f16", (kv, nq, 1, 1), "c", "m") if mask else None)
                            out.append(Case("FLASH_ATTN_EXT", srcs, (0.125, 0.0, 0.0), family="fa"))
    for D in (64, 128):
        for kt in ("f16", "q8_0"):
            for lq in ("c", "p12"):         # ggml_flash_attn_ext asserts 16-byte q row strides
                for lk in ("c", "p12", "pad"):
                    for nq in (1, 33):
                        srcs = (Src("f32", (D, nq, 4, 1), lq), Src(kt, (D, 64, 4, 1), lk), Src(kt, (D, 64, 4, 1), lk),
                                Src("f16", (64, nq, 1, 1), "c", "m"))
                        out.append(Case("FLASH_ATTN_EXT", srcs, (0.125, 0.0, 0.0), family="fa"))
                        if lq == "c" and lk == "c":
                            out.append(Case("FLASH_ATTN_EXT", srcs, (0.125, 8.0, 30.0), family="fa"))
    # ROPE: a [D, nh, ntok, 1], pos [ntok] (x4 for mrope/vision), freq factors [n_dims/2]
    for t in ("f32", "f16"):
        for L in ("c", "off", "pad", "p12", "s2"):
            for mode, nd, sec in ((0, 64, ()), (0, 32, ()), (2, 64, ()), (2, 32, ()),
                                  (8, 64, (21, 21, 21, 0)), (40, 64, (21, 21, 21, 0)), (24, 32, (16, 16, 0, 0))):
                npos = 5 * 4 if mode & 8 else 5
                for ff in (False, True):
                    if ff and (mode & 8 or nd != 64 or L not in ("c", "p12")):
                        continue
                    srcs = (Src(t, (64, 4, 5, 1), L), Src("i32", (npos,), "c", "s"),
                            Src("f32", (nd // 2,), "c", "p") if ff else None)
                    out.append(Case("ROPE", srcs, (nd, mode) + sec, family="rope"))
    return out


def _ssm_cases() -> list:
    out = []
    for d_inner in (64, 65):
        for n_t in (1, 8):
            for ls in ("c", "off", "pad", "p12", "s2"):
                for lc in ("c", "pad"):
                    out.append(Case("SSM_CONV", (Src("f32", (3 + n_t, d_inner, 2), ls), Src("f32", (4, d_inner), lc)),
                                    family="ssm"))
    # SSM_SCAN (Mamba-1: head_dim 1, A [d_state, n_head]; Mamba-2: head_dim > 1, A [1, n_head])
    for d_state, head_dim, n_head, n_group in ((16, 1, 32, 1), (128, 16, 8, 2), (64, 64, 2, 1)):
        n_tok, n_seqs = 5, 2
        A0 = d_state if head_dim == 1 else 1
        for lx in ("c", "s2", "p23"):       # ggml_ssm_scan asserts x->nb[1] == ne0 * nb0
            srcs = (Src("f32", (d_state, head_dim, n_head, n_seqs)), Src("f32", (head_dim, n_head, n_tok, n_seqs), lx),
                    Src("f32", (n_head, n_tok, n_seqs), "c", "p"), Src("f32", (A0, n_head), "c", "n"),
                    Src("f32", (d_state, n_group, n_tok, n_seqs)), Src("f32", (d_state, n_group, n_tok, n_seqs)),
                    Src("i32", (n_seqs,), "c", "s"))
            out.append(Case("SSM_SCAN", srcs, family="ssm"))
    # GATED_DELTA_NET (q, k, v [S_v, H, T, B], gate [1 or S_v, H, T, B], beta, state [S_v, S_v, H, B];
    # the harness l2-normalises q and k as models do): head sizes around the kernels' NSG = S_v / 32
    for S_v, kda in ((32, False), (64, False), (96, False), (128, False), (160, False), (256, False),
                     (64, True), (96, True)):
        H, T, B = 2, 3, 1
        x = lambda: Src("f32", (S_v, H, T, B))  # noqa: E731
        out.append(Case("GATED_DELTA_NET", (x(), x(), x(), Src("f32", (S_v if kda else 1, H, T, B), "c", "n"),
                                            Src("f32", (1, H, T, B), "c", "p"), Src("f32", (S_v, S_v, H, B))),
                        family="ssm"))
    # RWKV / GLA: [S, H, n_tokens], state [S*S*H, n_seqs]
    for S in (64, 32, 128, 16, 96):
        H, n_tok, n_seqs = 2, 4, 2
        x = lambda f="r": Src("f32", (S, H, n_tok), "c", f)  # noqa: E731
        st = Src("f32", (S * S * H, n_seqs))
        out.append(Case("RWKV_WKV6", (x(), x(), x(), Src("f32", (S, H)), x("n"), st), family="rwkv"))
        out.append(Case("RWKV_WKV7", (x(), x("n"), x(), x(), x(), x(), st), family="rwkv"))
        out.append(Case("GATED_LINEAR_ATTN", (x(), x(), x(), x("n"), st), (S ** -0.5,), family="rwkv"))
    for n in (3, 33, 64, 65):
        for k in (1, 5, 32):
            out.append(Case("SOLVE_TRI", (Src("f32", (n, n, 2, 1), "c", "d"), Src("f32", (k, n, 2, 1))), (1, 1, 0),
                            family="ssm"))
    return out


# Ops whose row/batch dimensions are probed near the 2^16 grid limit (ne00 kept small)
_GRID_OPS = (("SUM_ROWS", (), "r"), ("SOFT_MAX", (1.0, 0.0), "r"), ("NORM", (1e-5,), "r"),
             ("RMS_NORM", (1e-5,), "r"), ("ARGMAX", (), "u"), ("ARGSORT", ("asc",), "u"),
             ("CUMSUM", (), "r"), ("SCALE", (0.7, 0.1), "r"), ("TOP_K", (3,), "u"), ("L2_NORM", (1e-5,), "r"),
             ("MEAN", (), "r"), ("CONT", (), "r"), ("UNARY", ("silu",), "r"), ("GROUP_NORM", (2, 1e-5), "r"))
_LONG_ROW = (("CUMSUM", (), "r"), ("SUM_ROWS", (), "r"), ("SOFT_MAX", (1.0, 0.0), "r"), ("ARGSORT", ("asc",), "u"),
             ("NORM", (1e-5,), "r"), ("RMS_NORM", (1e-5,), "r"), ("ARGMAX", (), "u"), ("TOP_K", (3,), "u"),
             ("MEAN", (), "r"), ("L2_NORM", (1e-5,), "r"), ("SUM", (), "r"))


def _boundary_cases(bounds: list) -> list:
    out = []
    seen = set()

    def add(c: Case):
        if c.spec() not in seen:
            seen.add(c.spec())
            out.append(c)

    # generic grid boundaries (rows / batch dims around 2^16) and long rows (2^15, 2^16, 2^20)
    for op, params, fill in _GRID_OPS:
        for dim in ((1,) if op == "ARGMAX" else (1, 2, 3)):   # ggml_argmax takes a matrix
            for v in (65535, 65537):
                ne = [4, 1, 1, 1]
                ne[dim] = v
                add(Case(op, (Src("f32", tuple(ne), "c", fill),), params, family="boundary",
                         note=f"ne0{dim}={v} (grid limit 65535)"))
    for op, params, fill in _LONG_ROW:
        for v in (32769, 65537, 1048576, 1048577):
            add(Case(op, (Src("f32", (v, 2, 1, 1), "c", fill),), params, family="boundary",
                     note=f"ne00={v}"))
    # assert-derived boundaries
    for b in bounds:
        for v in sorted({b.limit, b.limit + 1}):
            for c in _bound_case(b, v):
                add(c)
    return out


def _bound_case(b: AssertBound, v: int) -> list:
    """Smallest cases that put the asserted variable at v; [] if no template or too large."""
    note = f"{b.file}:{b.line} {b.expr} -> {b.var}={v}"
    if v > 1 << 22:
        return []
    op, var = b.op, b.var
    out = []
    if op == "MUL_MAT" and var in ("ne12", "r2", "ne13", "r3"):
        for t in ("f32", "f16", "q8_0"):
            for N in (1, 4, 16):
                if var in ("ne12", "r2"):
                    for ne02 in (1, v) if var == "ne12" else (1,):
                        out.append(Case("MUL_MAT", (Src(t, (64, 3, ne02, 1)), Src("f32", (64, N, v, 1))),
                                        family="boundary", note=note))
                else:
                    out.append(Case("MUL_MAT", (Src(t, (64, 3, 1, 1)), Src("f32", (64, N, 1, v))),
                                    family="boundary", note=note))
    elif op == "MUL_MAT" and var in ("ne11", "ne1"):
        out.append(Case("MUL_MAT", (Src("f32", (64, 3)), Src("f32", (64, v))), family="boundary", note=note))
    elif op == "MUL_MAT_ID" and var in ("ne12", "ne13", "ne02", "ne21"):
        n_tok = v if var in ("ne12", "ne21") else 4
        n_exp = v if var == "ne02" else 8
        for t in ("f32", "q8_0"):
            for n_tok_ in sorted({n_tok, 33}) if var == "ne02" else (n_tok,):
                out.append(Case("MUL_MAT_ID", (Src(t, (64, 8, n_exp)), Src("f32", (64, 1, n_tok_)),
                                               Src("i32", (2, n_tok_), "c", f"i{n_exp}")), family="boundary", note=note))
    elif op == "FLASH_ATTN_EXT" and var in ("ne01", "ne1"):
        for mask in (False, True):
            out.append(Case("FLASH_ATTN_EXT", (Src("f32", (64, v, 1, 1)), Src("f16", (64, 32, 1, 1)),
                                               Src("f16", (64, 32, 1, 1)),
                                               Src("f16", (32, v, 1, 1), "c", "m") if mask else None),
                            (0.125, 0.0, 0.0), family="boundary", note=note))
    elif op == "CUMSUM" and var == "ne00":
        out.append(Case("CUMSUM", (Src("f32", (v, 2)),), family="boundary", note=note))
    elif op == "COUNT_EQUAL":
        pass   # nelements < 2^31: needs > 8 GB of int32 inputs (over the memory budget)
    elif op in ("SOFT_MAX", "ARGSORT", "TOP_K", "SUM_ROWS", "ARGMAX") and var == "ne00":
        out.append(Case(op, (Src("f32", (v, 2), "c", "u"),), (), family="boundary", note=note))
    return out


def _launch_limit_cases() -> list:
    """Ops whose threads per threadgroup or threadgroup memory are computed from a tensor shape with
    no check against the pipeline / device limit (the launch-limit source review of
    ggml-metal-ops.cpp): one case at the limit and one just past it. Apple M4 skips a threadgroup
    over maxTotalThreadsPerThreadgroup silently and wraps threadgroup addresses at 64 KiB, so the
    symptom is a wrong output (docs/apple-gpu.md 3.2, 6)."""
    out = []
    for ta in ("f32", "f16"):
        for kw, kh in ((32, 32), (33, 32)):       # one threadgroup of KW x KH threads (limit 1024)
            out.append(Case("CONV_TRANSPOSE_2D", (Src(ta, (kw, kh, 2, 3)), Src("f32", (10, 9, 3, 1))), (1,),
                            family="launch-limit"))
    for n in (2048, 2049):                        # 8 simdgroups x PAD(n, 32) floats = 32 * n bytes
        out.append(Case("SOLVE_TRI", (Src("f32", (n, n, 1, 1), "c", "d"), Src("f32", (4, n, 1, 1))), (1, 1, 0),
                        family="launch-limit"))
    return out


# ------------------------------------------------------------------ large offsets

TWO31, TWO32 = 1 << 31, 1 << 32


def _lcm(a: int, b: int) -> int:
    from math import gcd
    return a * b // gcd(a, b)


def _align(t: str) -> int:
    """Stride / offset granularity of a large-offset view: whole blocks, 16-byte aligned rows
    (misaligned rows are a different bug class)."""
    return _lcm(TYPE_SIZE[t], 16)


def row_bytes(t: str, ne0: int) -> int:
    return ne0 // BLOCK.get(t, 1) * TYPE_SIZE[t]


def _block_bytes(t: str, ne: tuple, D: int) -> int:
    """Bytes of the compact block formed by the dims other than D (bD_N layout)."""
    n = row_bytes(t, ne[0])
    for k in (1, 2, 3):
        if k != D:
            n *= ne[k]
    return n


def big_stride(t: str, ne: tuple, D: int, trigger: bool) -> int:
    """Stride of dim D for a bD_N view: trigger - the last slice starts past 2^32 (with ne_D >= 3
    some slice also starts in (2^31, 2^32)); control - every byte of the view is below 2^31."""
    ne = tuple(ne) + (1,) * (4 - len(ne))
    A, m, blk = _align(t), ne[D] - 1, _block_bytes(t, ne, D)
    if m < 1:
        raise ValueError("bD_N needs ne[D] >= 2")
    if trigger:
        n = -(-(TWO32 + 64) // m)
        return max(-(-n // A) * A, -(-blk // A) * A)
    n = (TWO31 - 64 - blk) // m
    return n // A * A


def big_offset(t: str, nbytes: int, trigger: bool) -> int:
    """Byte offset of an oN view: trigger just past 2^32, control ending below 2^31."""
    A = _align(t)
    if trigger:
        return -(-(TWO32 + 1) // A) * A
    return (TWO31 - 64 - nbytes) // A * A


def span_bytes(s: Src) -> int:
    """Bytes of the base tensor behind a source (the buffer the view lives in)."""
    big = big_layout(s.layout)
    rb = row_bytes(s.type, s.ne[0]) if s.type in TYPE_SIZE else s.ne[0] * 4
    nrows = s.ne[1] * s.ne[2] * s.ne[3]
    if big is None:
        return rb * nrows
    kind, D, N = big
    if kind == "o":
        return N + rb * nrows
    return (s.ne[D] - 1) * N + _block_bytes(s.type, s.ne, D)


def _bsrc(t: str, ne: tuple, D: int, trig: bool, fill: str = "r") -> Src:
    ne = tuple(ne) + (1,) * (4 - len(ne))
    return Src(t, ne, f"b{D}_{big_stride(t, ne, D, trig)}", fill)


def _osrc(t: str, ne: tuple, trig: bool, fill: str = "r") -> Src:
    ne = tuple(ne) + (1,) * (4 - len(ne))
    n = 1
    for x in ne[1:]:
        n *= x
    return Src(t, ne, f"o{big_offset(t, row_bytes(t, ne[0]) * n, trig)}", fill)


def src_bytes(s: Src) -> int:
    """Bytes the source's elements occupy (its rows; for a bD_N / oN view only the view)."""
    rb = row_bytes(s.type, s.ne[0]) if s.type in TYPE_SIZE else s.ne[0] * 4
    return rb * s.ne[1] * s.ne[2] * s.ne[3]


def _dense_big(s) -> bool:
    return s is not None and s.layout == "c" and s.type in TYPE_SIZE and src_bytes(s) > TWO31


def _shrink_below_2g(s: Src) -> tuple:
    """(src, old, new): the outermost dim > 1 of a dense source reduced so that it ends below 2^31."""
    ne = list(s.ne)
    d = max(k for k in range(4) if ne[k] > 1)
    per = src_bytes(s) // ne[d]
    new = (TWO31 - (1 << 20)) // per
    if d == 0 and s.type in BLOCK:
        new = new // BLOCK[s.type] * BLOCK[s.type]
    old, ne[d] = ne[d], new
    return Src(s.type, tuple(ne), s.layout, s.fill), old, new


def control_of(c: Case):
    """The control of a large-offset trigger: the same case with every bD_N / oN source moved
    below 2^31 and every dense source over 2^31 bytes cut down below 2^31 (with the index fills
    eN that address its rows following it); None if the case has none of these."""
    srcs, changed = [], False
    renames = {}
    for s in c.srcs:
        if _dense_big(s):
            s2, old, new = _shrink_below_2g(s)
            renames[f"e{old}"] = f"e{new}"
            srcs.append(s2)
            changed = True
            continue
        big = None if s is None else big_layout(s.layout)
        if big is None:
            srcs.append(s)
            continue
        changed = True
        kind, D, _ = big
        if kind == "b":
            srcs.append(Src(s.type, s.ne, f"b{D}_{big_stride(s.type, s.ne, D, False)}", s.fill))
        else:
            srcs.append(Src(s.type, s.ne, f"o{big_offset(s.type, row_bytes(s.type, s.ne[0]) * s.ne[1] * s.ne[2] * s.ne[3], False)}",
                            s.fill))
    if not changed:
        return None
    # other sources sized by the cut dimension (an attention mask over the KV positions) follow it
    dims = {int(k[1:]): int(v[1:]) for k, v in renames.items() if int(k[1:]) > 65536}
    srcs = [Src(x.type, tuple(dims.get(n, n) for n in x.ne), x.layout, renames.get(x.fill, x.fill))
            if x is not None else None for x in srcs]
    return Case(c.op, tuple(srcs), c.params, family=c.family, note="large-offset control")


def is_large_offset_trigger(c: Case) -> bool:
    return any(s is not None and (_dense_big(s) or (b := big_layout(s.layout)) is not None and
               (b[2] >= TWO31 if b[0] == "o" else (s.ne[b[1]] - 1) * b[2] >= TWO31)) for s in c.srcs)


def resident_bytes(c: Case) -> int:
    """Bytes of the inputs that are actually written (a bD_N / oN view maps only its rows)."""
    return sum(src_bytes(s) for s in c.srcs if s is not None)


def _rows_past(t: str, ne0: int, limit: int) -> int:
    """Smallest row count of a contiguous [ne0, n] tensor whose rows reach past `limit` bytes by 1 MiB."""
    return -(-(limit + (1 << 20)) // row_bytes(t, ne0))


def _large_offset_cases() -> list:
    """One source of each case is a small view spread over a 4 GiB buffer (bD_N with slices past
    2^31 and 2^32, or oN at an offset past 2^32): every place that computes a byte offset, an
    element index or a pointer increment in 32 bits wraps there. Each trigger is followed by its
    control (the same views below 2^31). Data are small integers (gK) where the op allows it,
    so the CPU and Metal results agree exactly."""
    out = []

    def add(op, srcs, params, note):
        trig = Case(op, tuple(srcs), params, family="large-offset", note=note)
        out.extend((trig, control_of(trig)))

    def pair(op, srcs_fn, params=()):
        add(op, srcs_fn(True), params, "large-offset trigger")

    mm_types = ("f32", "f16", "bf16", "q8_0", "q4_0", "q4_K", "mxfp4")
    for t in mm_types:
        K = 256 if BLOCK.get(t) == 256 else 64
        for N in (1, 4, 32):
            # weight rows / weight batches / activation rows spread past 2^31 and 2^32
            pair("MUL_MAT", lambda tr, t=t, K=K, N=N: (_bsrc(t, (K, 3), 1, tr, "g5"), Src("f32", (K, N), "c", "g5")))
            pair("MUL_MAT", lambda tr, t=t, K=K, N=N: (_bsrc(t, (K, 3, 3), 2, tr, "g5"), Src("f32", (K, N, 3), "c", "g5")))
            pair("MUL_MAT", lambda tr, t=t, K=K, N=N: (_osrc(t, (K, 3), tr, "g5"), Src("f32", (K, N), "c", "g5")))
        if t in ("f32", "f16"):
            for N in (3, 33):
                pair("MUL_MAT", lambda tr, t=t, K=K, N=N: (Src(t, (K, 5), "c", "g5"), _bsrc("f32", (K, N), 1, tr, "g5")))
                pair("MUL_MAT", lambda tr, t=t, K=K, N=N: (Src(t, (K, 5, 3), "c", "g5"),
                                                            _bsrc("f32", (K, N, 3), 2, tr, "g5")))
    for t in ("f32", "f16", "q8_0", "q4_0"):
        for n_tok, ne11 in ((1, 1), (4, 2), (33, 2)):
            # experts spread over 4 GiB (expert stride nb02)
            pair("MUL_MAT_ID", lambda tr, t=t, n_tok=n_tok, ne11=ne11: (
                _bsrc(t, (64, 16, 3), 2, tr, "g5"), Src("f32", (64, ne11, n_tok), "c", "g5"),
                Src("i32", (2, n_tok), "c", "i3")))
            pair("MUL_MAT_ID", lambda tr, t=t, n_tok=n_tok, ne11=ne11: (
                _bsrc(t, (64, 3, 3), 1, tr, "g5"), Src("f32", (64, ne11, n_tok), "c", "g5"),
                Src("i32", (2, n_tok), "c", "i3")))
    for t in ("f32", "f16", "bf16", "q8_0", "q4_0", "q4_K", "i32"):
        n = 256 if BLOCK.get(t) == 256 else 64
        pair("GET_ROWS", lambda tr, t=t, n=n: (_bsrc(t, (n, 3), 1, tr, "g5"), Src("i32", (5,), "c", "i3")))
        pair("GET_ROWS", lambda tr, t=t, n=n: (_bsrc(t, (n, 4, 3), 2, tr, "g5"), Src("i32", (5, 3), "c", "i4")))
        pair("GET_ROWS", lambda tr, t=t, n=n: (_osrc(t, (n, 3), tr, "g5"), Src("i32", (5,), "c", "i3")))
    for t in ("f32", "f16", "bf16", "q8_0", "q4_0"):
        n = 64
        for it in ("i32", "i64"):
            # rows written into a destination (a KV cache) spread over 4 GiB
            pair("SET_ROWS", lambda tr, t=t, n=n, it=it: (_bsrc(t, (n, 3), 1, tr, "z"), Src("f32", (n, 3), "c", "g5"),
                                                          Src(it, (3,), "c", "s")))
            pair("SET_ROWS", lambda tr, t=t, n=n, it=it: (_bsrc(t, (n, 4, 3), 2, tr, "z"), Src("f32", (n, 2, 3), "c", "g5"),
                                                          Src(it, (2, 3), "c", "i4")))
        pair("SET_ROWS", lambda tr, t=t, n=n: (_osrc(t, (n, 3), tr, "z"), Src("f32", (n, 3), "c", "g5"),
                                               Src("i64", (3,), "c", "s")))
    for t, dst in (("f32", "f32"), ("f32", "f16"), ("f16", "f32"), ("f16", "f16"), ("f32", "q8_0"), ("f32", "q4_0"),
                   ("q8_0", "f32"), ("bf16", "f32"), ("i32", "i32")):
        for D, ne in ((1, (64, 3, 2)), (2, (64, 2, 3)), (3, (64, 2, 2, 3))):
            pair("CPY", lambda tr, t=t, D=D, ne=ne: (_bsrc(t, ne, D, tr, "g5"),), (dst,))
        pair("CPY", lambda tr, t=t: (_osrc(t, (64, 3, 2), tr, "g5"),), (dst,))
        # copy into a destination view spread over 4 GiB
        if t != "q8_0":
            pair("CPY_INTO", lambda tr, t=t, dst=dst: (Src(t, (64, 3, 2), "c", "g5"), _bsrc(dst, (64, 3, 2), 1, tr, "z")))
            pair("CPY_INTO", lambda tr, t=t, dst=dst: (Src(t, (64, 2, 3), "c", "g5"), _bsrc(dst, (64, 2, 3), 2, tr, "z")))
    for op in ("ADD", "MUL", "SUB", "DIV"):
        for t in ("f32", "f16"):
            fill_b = "p" if op == "DIV" else "g5"
            for D, ne in ((1, (64, 3, 2)), (2, (64, 2, 3))):
                pair(op, lambda tr, t=t, D=D, ne=ne, fb=fill_b: (_bsrc(t, ne, D, tr, "g5"), Src(t, ne, "c", fb)))
                pair(op, lambda tr, t=t, D=D, ne=ne, fb=fill_b: (Src(t, ne, "c", "g5"), _bsrc(t, ne, D, tr, fb)))
            pair(op, lambda tr, t=t, fb=fill_b: (_bsrc(t, (64, 3, 2), 1, tr, "g5"), Src(t, (64, 1, 1), "c", fb)))
            pair(op, lambda tr, t=t, fb=fill_b: (_osrc(t, (64, 3, 2), tr, "g5"), Src(t, (64, 3, 2), "c", fb)))
    rowops = (("SUM_ROWS", (), "g5"), ("MEAN", (), "g5"), ("SUM", (), "g5"), ("NORM", (1e-5,), "r"),
              ("RMS_NORM", (1e-5,), "r"), ("L2_NORM", (1e-5,), "r"), ("ARGMAX", (), "u"), ("ARGSORT", ("asc",), "u"),
              ("TOP_K", (3,), "u"), ("SCALE", (0.5, 0.25), "g5"), ("CUMSUM", (), "g5"), ("SQR", (), "g5"),
              ("CLAMP", (-0.3, 0.4), "r"), ("CONT", (), "g5"), ("DUP", (), "g5"), ("UNARY", ("silu",), "r"),
              ("UNARY", ("neg",), "g5"), ("LEAKY_RELU", (0.1,), "r"), ("SOFT_MAX", (1.0, 0.0), "r"),
              ("GROUP_NORM", (2, 1e-5), "r"), ("PAD", (3, 2, 1, 0), "g5"), ("ROLL", (1, -1, 0, 0), "g5"),
              ("REPEAT", (128, 3, 2, 2), "g5"), ("UPSCALE", (0, 128, 6, 2, 1), "g5"), ("GLU", ("swiglu", 0), "r"))
    for op, params, fill in rowops:
        for t in (("f32", "f16") if op in ("SUM_ROWS", "NORM", "RMS_NORM", "SCALE", "CONT", "UNARY", "ARGMAX") else ("f32",)):
            shapes = ((1, (64, 3, 2)), (2, (64, 2, 3))) if op not in ("ARGMAX",) else ((1, (64, 3)),)
            for D, ne in shapes:
                pair(op, lambda tr, t=t, D=D, ne=ne, fill=fill: (_bsrc(t, ne, D, tr, fill),), params)
            pair(op, lambda tr, t=t, fill=fill, ne=shapes[0][1]: (_osrc(t, ne, tr, fill),), params)
    # SOFT_MAX with a mask, both contiguous at an offset past 2^32
    pair("SOFT_MAX", lambda tr: (_osrc("f32", (64, 3, 2), tr), _osrc("f16", (64, 3), tr, "m")), (0.5, 0.0))
    for t in ("f32", "f16"):
        for mode in (0, 2):
            # rope on K-cache-like views: tokens (dim 2) or heads (dim 1) spread over 4 GiB
            pair("ROPE", lambda tr, t=t: (_bsrc(t, (64, 4, 3), 2, tr), Src("i32", (3,), "c", "s")), (64, mode))
            pair("ROPE", lambda tr, t=t: (_bsrc(t, (64, 3, 2), 1, tr), Src("i32", (2,), "c", "s")), (64, mode))
            pair("ROPE", lambda tr, t=t: (_osrc(t, (64, 4, 3), tr), Src("i32", (3,), "c", "s")), (64, mode))
    for D in (64, 128):
        for kt in ("f16", "f32", "bf16", "q8_0", "q4_0"):
            # (KV positions far apart, nb11 / nb21 near 2^31, are not generated: the pad scratch the
            # host allocates is nb11 * 32 * heads bytes, so the allocation fails; the dense cases
            # below put the KV positions past 2^31 the realistic way)
            for nq in (1, 8, 33):
                # KV heads spread over 4 GiB (nb12 / nb22)
                pair("FLASH_ATTN_EXT", lambda tr, D=D, kt=kt, nq=nq: (
                    Src("f32", (D, nq, 3, 1)), _bsrc(kt, (D, 32, 3, 1), 2, tr), _bsrc(kt, (D, 32, 3, 1), 2, tr),
                    Src("f16", (32, nq, 1, 1), "c", "m")), (0.125, 0.0, 0.0))
                pair("FLASH_ATTN_EXT", lambda tr, D=D, kt=kt, nq=nq: (
                    Src("f32", (D, nq, 2, 1)), _osrc(kt, (D, 32, 2, 1), tr), _osrc(kt, (D, 32, 2, 1), tr),
                    Src("f16", (32, nq, 1, 1), "c", "m")), (0.125, 0.0, 0.0))
                if kt == "f16" and nq > 1:
                    # mask rows (queries) spread over 4 GiB (nb31)
                    pair("FLASH_ATTN_EXT", lambda tr, D=D, nq=nq: (
                        Src("f32", (D, nq, 2, 1)), Src("f16", (D, 32, 2, 1)), Src("f16", (D, 32, 2, 1)),
                        _bsrc("f16", (32, nq, 1, 1), 1, tr, "m")), (0.125, 0.0, 0.0))
    for t in ("f32", "f16", "i32"):
        for dim in (0, 1, 2):
            pair("CONCAT", lambda tr, t=t: (_bsrc(t, (64, 3, 2), 1, tr, "g5"), Src(t, (64, 3, 2), "c", "g5")), (dim,))
            pair("CONCAT", lambda tr, t=t: (Src(t, (64, 3, 2), "c", "g5"), _bsrc(t, (64, 3, 2), 1, tr, "g5")), (dim,))
    # convolution inputs: channels (dim 2) or images (dim 3) spread over 4 GiB
    for ta in ("f32", "f16"):
        pair("CONV_2D", lambda tr, ta=ta: (Src(ta, (3, 3, 3, 4), "c", "g3"), _bsrc("f32", (10, 9, 3, 2), 2, tr, "g3")),
             (1, 1, 1, 1, 1, 1))
        pair("CONV_2D", lambda tr, ta=ta: (Src(ta, (3, 3, 3, 4), "c", "g3"), _bsrc("f32", (10, 9, 3, 3), 3, tr, "g3")),
             (1, 1, 1, 1, 1, 1))
        pair("IM2COL", lambda tr, ta=ta: (Src(ta, (3, 3, 3, 4), "c", "g3"), _bsrc("f32", (10, 9, 3, 2), 2, tr, "g3")),
             (1, 1, 1, 1, 1, 1, 1, "f32"))
        pair("CONV_2D_DW", lambda tr, ta=ta: (Src(ta, (3, 3, 1, 3), "c", "g3"), _bsrc("f32", (10, 9, 3, 2), 2, tr, "g3")),
             (1, 1, 1, 1, 1, 1))
    pair("ADD_ID", lambda tr: (_bsrc("f32", (16, 3, 4), 1, tr, "g5"), Src("f32", (16, 5), "c", "g5"),
                               Src("i32", (3, 4), "c", "i5")))
    pair("COUNT_EQUAL", lambda tr: (_bsrc("i32", (64, 3, 2), 1, tr, "g3"), Src("i32", (64, 3, 2), "c", "g3")))
    pair("ACC", lambda tr: (Src("f32", (17, 7, 3, 2), "c", "g5"), _bsrc("f32", (10, 5, 3, 2), 1, tr, "g5")), (2,))

    # dense tensors past 4 GiB (2 GiB for attention, whose K and V are both resident): an output
    # matrix with a large vocabulary, an embedding table, MoE experts, a long-context KV cache
    def dense(op, srcs, params=()):
        add(op, srcs, params, "large-offset dense trigger")

    K = 4096
    for t in ("f32", "f16", "q8_0", "q4_0", "q4_K"):
        R = _rows_past(t, K, TWO32)
        for N in ((1,) if t == "q4_K" else (1, 8)):     # q4_K quantization of 4 GiB takes minutes
            dense("MUL_MAT", (Src(t, (K, R), "c", "g5"), Src("f32", (K, N), "c", "g5")))
        if t != "q4_K":
            dense("GET_ROWS", (Src(t, (K, R), "c", "g5"), Src("i32", (8,), "c", f"e{R}")))
    for op, fill in (("SUM_ROWS", "g5"), ("ARGMAX", "u"), ("MEAN", "g5")):
        dense(op, (Src("f32", (K, _rows_past("f32", K, TWO32)), "c", fill),))
    for t, M in (("q4_0", 8192), ("f16", 2048)):
        E = _rows_past(t, K * M, TWO32)
        for n_tok, ne11 in ((1, 1), (33, 2)):
            dense("MUL_MAT_ID", (Src(t, (K, M, E), "c", "g5"), Src("f32", (K, ne11, n_tok), "c", "g5"),
                                 Src("i32", (2, n_tok), "c", f"e{E}")))
    # (no dense copies: their output of 2^30 elements would be compared as two f32 vectors of 4 GiB)
    n_kv = _rows_past("f16", 64, TWO31)
    for nq in (1, 8, 24):                                 # vec kernel below 20 queries, tiled above
        # only the last two KV positions (past 2^31 bytes) are visible: a wrapped K/V offset changes the output
        dense("FLASH_ATTN_EXT", (Src("f32", (64, nq, 1, 1)), Src("f16", (64, n_kv, 1, 1)), Src("f16", (64, n_kv, 1, 1)),
                                 Src("f16", (n_kv, nq, 1, 1), "c", "l2")), (0.125, 0.0, 0.0))
    return out


# Ops whose result does not depend on how the (contiguous) inputs are split into dimensions: the
# result on the inputs reshaped to 1-D must be the same (scalar outputs) or hold the same values.
RESHAPE_INVARIANT = {"COUNT_EQUAL", "SUM", "UNARY", "SQR", "SQRT", "LOG", "SIN", "COS", "SCALE", "CLAMP",
                     "LEAKY_RELU", "FILL", "CONT", "DUP", "CPY"}
_FLAT_FILLS = set("rpnzwxg")     # fills that depend only on the flat element index


def flat_sibling(c: Case):
    """The same case with every input reshaped to [n, 1, 1, 1] (same flat data), or None when the
    op or the inputs do not allow it. Used to cross-check the CPU reference: if the CPU result of
    the sibling differs from the CPU result of the case while Metal agrees with the sibling, the
    CPU reference is the wrong one."""
    if c.op not in RESHAPE_INVARIANT or not c.srcs:
        return None
    if any(s is None or s.layout != "c" or s.fill[0] not in _FLAT_FILLS for s in c.srcs):
        return None
    if len({s.ne for s in c.srcs}) != 1 or c.srcs[0].ne[1:] == (1, 1, 1):
        return None
    srcs = tuple(Src(s.type, (s.nelements, 1, 1, 1), "c", s.fill) for s in c.srcs)
    return Case(c.op, srcs, c.params, family=c.family, note="flat sibling")


def bound_gaps(bounds: list) -> list:
    """[(bound, reason)] for derived bounds that get no crossing case."""
    out = []
    for b in bounds:
        if _bound_case(b, b.limit + 1):
            continue
        if b.limit + 1 > 1 << 22 or b.op == "COUNT_EQUAL":
            why = f"crossing {b.var} = {b.limit + 1} needs more than the 4 GB memory budget"
        else:
            why = f"no case template for {b.op or b.func}.{b.var}"
        out.append((b, why))
    return out


def generate(bounds: list = (), ops=None, families=None, gaps: list = ()) -> list:
    """All cases, deterministic order. ops / families: optional filters (GGML op names /
    family names). gaps: predicate_gaps, one transposed case each (family "predicate")."""
    base = _rowwise_cases() + _binary_cases() + _matmul_cases() + _conv_cases() + _attn_cases() + _ssm_cases()
    cases = (base + _launch_limit_cases() + _boundary_cases(list(bounds)) + _large_offset_cases()
             + _predicate_cases(list(gaps), base))
    seen, out = set(), []
    for c in cases:
        s = c.spec()
        if s in seen:
            continue
        if ops and c.op not in ops:
            continue
        if families and c.family not in families:
            continue
        seen.add(s)
        out.append(c)
    return out


MEMORY_BUDGET = 3 << 30   # bytes; keeps CPU + CPU-reference + Metal copies under 4 GB
LARGE_BUDGET = 5 << 30    # large-offset family: resident input bytes (CPU and Metal run one after the other)


def within_budget(c: Case) -> bool:
    if c.family == "large-offset":
        return resident_bytes(c) <= LARGE_BUDGET
    return 3 * c.nbytes_estimate() < MEMORY_BUDGET
