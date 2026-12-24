"""Dev-only ESBMC/VerCors/Alive2 conformance kernel and AIR test snippet generator.

Generates three classes of differential/conformance inputs (never assigning bug tiers directly;
all verdicts still go through Lean deciders):
1. ESBMC `ConformanceGen`-style paired Metal kernels (`generate_paired_conformance_kernels`):
   - `folded_msl`: compile-time constant expression evaluated by the Metal compiler front-end.
   - `unfolded_msl`: runtime buffer-loaded expression executed on the Metal GPU back-end.
   Divergence between folded and unfolded outputs catches Metal front-end/back-end bugs.
2. VerCors/TorchLean special-value edge-case seeds (`SPECIAL_FLOAT_SEEDS`) and paired ReLU
   `-0.0f` Metal kernel templates (`y < 0 ? 0 : y` vs `fmax(y, 0)`).
3. Alive2 `BugList.md` `undef`/`poison` AIR (`.ll`) test snippet builders for `select`,
   `shufflevector`, and `getelementptr inbounds`.
"""
from __future__ import annotations

import math
import re
import struct
from collections.abc import Sequence

__all__ = [
    "SPECIAL_FLOAT_SEEDS",
    "RELU_BRANCH_MSL",
    "RELU_FMAX_MSL",
    "generate_paired_conformance_kernels",
    "generate_relu_negzero_pair",
    "generate_special_float_cases",
    "build_alive2_select_undef_poison_air",
    "build_alive2_shufflevector_undef_poison_air",
    "build_alive2_gep_inbounds_poison_air",
    "build_alive2_snippets",
]

# VerCors/TorchLean special-value edge-case seed set (preserves exact -0.0 and +0.0 sign bits).
SPECIAL_FLOAT_SEEDS: tuple[float, ...] = (
    -0.0,
    +0.0,
    float("nan"),
    float("inf"),
    float("-inf"),
)

_DTYPE_MAP: dict[str, tuple[str, bool]] = {
    "float": ("float", True),
    "float32": ("float", True),
    "f32": ("float", True),
    "half": ("half", True),
    "float16": ("half", True),
    "f16": ("half", True),
    "bfloat": ("bfloat", True),
    "bfloat16": ("bfloat", True),
    "bf16": ("bfloat", True),
    "int": ("int", False),
    "int32": ("int", False),
    "i32": ("int", False),
    "uint": ("uint", False),
    "uint32": ("uint", False),
    "u32": ("uint", False),
    "short": ("short", False),
    "int16": ("short", False),
    "i16": ("short", False),
    "ushort": ("ushort", False),
    "uint16": ("ushort", False),
    "u16": ("ushort", False),
    "long": ("long", False),
    "int64": ("long", False),
    "i64": ("long", False),
    "ulong": ("ulong", False),
    "uint64": ("ulong", False),
    "u64": ("ulong", False),
}

_BINARY_INFIX_OPS: dict[str, str] = {
    "add": "+",
    "sub": "-",
    "mul": "*",
    "div": "/",
    "and": "&",
    "or": "|",
    "xor": "^",
    "shl": "<<",
    "shr": ">>",
}

_BINARY_FUNC_OPS: frozenset[str] = frozenset({
    "min", "max", "fmin", "fmax", "fmod", "rem", "pow", "copysign", "atan2", "fma",
})

_UNARY_OPS: frozenset[str] = frozenset({
    "neg", "abs", "fabs", "sqrt", "rsqrt", "floor", "ceil", "trunc", "round",
    "sin", "cos", "exp", "log", "not", "relu_branch", "relu_fmax",
})


def _norm_dtype(dtype: str) -> tuple[str, bool]:
    key = (dtype or "").strip().lower()
    if key not in _DTYPE_MAP:
        raise ValueError(f"unsupported Metal dtype: {dtype!r}")
    return _DTYPE_MAP[key]


def _format_msl_literal(msl_type: str, is_float: bool, val: int | float) -> str:
    if is_float:
        fv = float(val)
        if math.isnan(fv):
            base = "NAN"
        elif math.isinf(fv):
            base = "INFINITY" if fv > 0 else "(-INFINITY)"
        elif fv == 0.0:
            base = "(-0.0f)" if math.copysign(1.0, fv) < 0 else "(0.0f)"
        else:
            # Round-trip through float32 for `float`, exact hex float for unambiguous folding.
            if msl_type == "float":
                packed = struct.unpack("<f", struct.pack("<f", fv))[0]
                base = f"{packed.hex()}f"
            else:
                base = f"{fv.hex()}f"
        return base if msl_type == "float" else f"static_cast<{msl_type}>({base})"

    iv = int(val)
    if msl_type == "uint":
        return f"{iv & 0xFFFFFFFF}u"
    if msl_type == "ulong":
        return f"{iv & 0xFFFFFFFFFFFFFFFF}ull"
    if msl_type == "long":
        return f"{iv}ll"
    if msl_type in ("short", "ushort"):
        return f"static_cast<{msl_type}>({iv})"
    return str(iv)


def _build_msl_expr(op: str, msl_type: str, is_float: bool, a: str, b: str | None) -> tuple[str, bool]:
    """Return `(msl_expr, is_binary)` for operation `op`."""
    op_low = (op or "").strip().lower()
    if op_low in _UNARY_OPS:
        zero = _format_msl_literal(msl_type, is_float, 0.0 if is_float else 0)
        if op_low == "neg":
            return f"(-({a}))", False
        if op_low == "not":
            if is_float:
                raise ValueError("bitwise 'not' is only valid for integer dtypes")
            return f"(~({a}))", False
        if op_low in ("abs", "fabs"):
            fn = "fabs" if is_float else "abs"
            return f"{fn}({a})", False
        if op_low == "relu_branch":
            return f"(({a}) < {zero} ? {zero} : ({a}))", False
        if op_low == "relu_fmax":
            fn = "fmax" if is_float else "max"
            return f"{fn}({a}, {zero})", False
        return f"{op_low}({a})", False

    if b is None:
        raise ValueError(f"binary op {op!r} requires val_b")
    if op_low in _BINARY_INFIX_OPS:
        if op_low in ("and", "or", "xor", "shl", "shr") and is_float:
            raise ValueError(f"bitwise op {op!r} is only valid for integer dtypes")
        sym = _BINARY_INFIX_OPS[op_low]
        return f"(({a}) {sym} ({b}))", True
    if op_low in _BINARY_FUNC_OPS:
        if op_low == "rem":
            return (f"fmod({a}, {b})" if is_float else f"(({a}) % ({b}))"), True
        if op_low == "min":
            fn = "fmin" if is_float else "min"
            return f"{fn}({a}, {b})", True
        if op_low == "max":
            fn = "fmax" if is_float else "max"
            return f"{fn}({a}, {b})", True
        if op_low == "fma":
            one = _format_msl_literal(msl_type, is_float, 1.0 if is_float else 1)
            return f"fma({a}, {b}, {one})", True
        return f"{op_low}({a}, {b})", True
    raise ValueError(f"unsupported conformance op: {op!r}")


def generate_paired_conformance_kernels(
    op: str,
    dtype: str,
    val_a: int | float,
    val_b: int | float | None = None,
    *,
    kernel_prefix: str = "conf",
) -> tuple[str, str]:
    """ESBMC `ConformanceGen`-style paired Metal kernel generator.

    Returns `(folded_msl, unfolded_msl)`:
    - `folded_msl`: embeds `val_a` (and `val_b`) as compile-time `constant`/`constexpr` literals
      so the Metal front-end constant-folds the expression.
    - `unfolded_msl`: loads `a` (and `b`) from runtime device buffers so the GPU back-end
      executes the hardware instructions directly.
    """
    msl_type, is_float = _norm_dtype(dtype)
    op_clean = re.sub(r"[^A-Za-z0-9_]", "_", op.strip().lower())
    expr_folded, is_binary = _build_msl_expr(op, msl_type, is_float, "a", "b" if val_b is not None else None)
    expr_unfolded, _ = _build_msl_expr(op, msl_type, is_float, "a", "b" if is_binary else None)

    lit_a = _format_msl_literal(msl_type, is_float, val_a)
    folded_decls = [f"    const {msl_type} a = {lit_a};"]
    if is_binary:
        assert val_b is not None
        lit_b = _format_msl_literal(msl_type, is_float, val_b)
        folded_decls.append(f"    const {msl_type} b = {lit_b};")

    folded_msl = "\n".join([
        "#include <metal_stdlib>",
        "using namespace metal;",
        f"kernel void {kernel_prefix}_{op_clean}_{msl_type}_folded(",
        f"    device {msl_type}* out [[buffer(0)]],",
        "    uint gid [[thread_position_in_grid]]) {",
        *folded_decls,
        f"    out[gid] = static_cast<{msl_type}>({expr_folded});",
        "}",
        "",
    ])

    if is_binary:
        unfolded_params = [
            f"    device const {msl_type}* in_a [[buffer(0)]],",
            f"    device const {msl_type}* in_b [[buffer(1)]],",
            f"    device {msl_type}* out [[buffer(2)]],",
            "    uint gid [[thread_position_in_grid]]) {",
        ]
        unfolded_loads = [
            f"    {msl_type} a = in_a[gid];",
            f"    {msl_type} b = in_b[gid];",
        ]
    else:
        unfolded_params = [
            f"    device const {msl_type}* in_a [[buffer(0)]],",
            f"    device {msl_type}* out [[buffer(1)]],",
            "    uint gid [[thread_position_in_grid]]) {",
        ]
        unfolded_loads = [
            f"    {msl_type} a = in_a[gid];",
        ]

    unfolded_msl = "\n".join([
        "#include <metal_stdlib>",
        "using namespace metal;",
        f"kernel void {kernel_prefix}_{op_clean}_{msl_type}_unfolded(",
        *unfolded_params,
        *unfolded_loads,
        f"    out[gid] = static_cast<{msl_type}>({expr_unfolded});",
        "}",
        "",
    ])
    return folded_msl, unfolded_msl


# --------------------------------------------------------------------------- VerCors/TorchLean ReLU -0.0f templates

RELU_BRANCH_MSL = """#include <metal_stdlib>
using namespace metal;
kernel void relu_branch_negzero(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    float y = inp[gid];
    out[gid] = (y < 0.0f) ? 0.0f : y;
}
"""

RELU_FMAX_MSL = """#include <metal_stdlib>
using namespace metal;
kernel void relu_fmax_negzero(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    float y = inp[gid];
    out[gid] = fmax(y, 0.0f);
}
"""


def generate_relu_negzero_pair(dtype: str = "float") -> tuple[str, str]:
    """Return paired ReLU Metal kernels (`y < 0 ? 0 : y` vs `fmax(y, 0)`) for `-0.0` / `NaN` tests."""
    msl_type, is_float = _norm_dtype(dtype)
    if not is_float:
        raise ValueError(f"ReLU -0.0 pair requires a floating-point dtype, got {dtype!r}")
    if msl_type == "float":
        return RELU_BRANCH_MSL, RELU_FMAX_MSL
    zero = _format_msl_literal(msl_type, True, 0.0)
    branch = "\n".join([
        "#include <metal_stdlib>",
        "using namespace metal;",
        f"kernel void relu_branch_negzero_{msl_type}(",
        f"    device const {msl_type}* inp [[buffer(0)]],",
        f"    device {msl_type}* out [[buffer(1)]],",
        "    uint gid [[thread_position_in_grid]]) {",
        f"    {msl_type} y = inp[gid];",
        f"    out[gid] = (y < {zero}) ? {zero} : y;",
        "}",
        "",
    ])
    fmax_k = "\n".join([
        "#include <metal_stdlib>",
        "using namespace metal;",
        f"kernel void relu_fmax_negzero_{msl_type}(",
        f"    device const {msl_type}* inp [[buffer(0)]],",
        f"    device {msl_type}* out [[buffer(1)]],",
        "    uint gid [[thread_position_in_grid]]) {",
        f"    {msl_type} y = inp[gid];",
        f"    out[gid] = fmax(y, {zero});",
        "}",
        "",
    ])
    return branch, fmax_k


def generate_special_float_cases(
    op: str,
    dtype: str = "float",
    *,
    seeds: Sequence[float] = SPECIAL_FLOAT_SEEDS,
) -> list[dict]:
    """Generate paired `(folded_msl, unfolded_msl)` conformance cases across `SPECIAL_FLOAT_SEEDS`."""
    op_low = op.strip().lower()
    is_unary = op_low in _UNARY_OPS
    cases: list[dict] = []
    if is_unary:
        for i, a in enumerate(seeds):
            folded, unfolded = generate_paired_conformance_kernels(
                op, dtype, a, None, kernel_prefix=f"conf_s{i}"
            )
            cases.append({
                "op": op_low,
                "dtype": dtype,
                "val_a": a,
                "val_b": None,
                "folded_msl": folded,
                "unfolded_msl": unfolded,
            })
        return cases

    for i, a in enumerate(seeds):
        for j, b in enumerate(seeds):
            folded, unfolded = generate_paired_conformance_kernels(
                op, dtype, a, b, kernel_prefix=f"conf_s{i}_{j}"
            )
            cases.append({
                "op": op_low,
                "dtype": dtype,
                "val_a": a,
                "val_b": b,
                "folded_msl": folded,
                "unfolded_msl": unfolded,
            })
    return cases


# --------------------------------------------------------------------------- Alive2 BugList.md undef/poison AIR builders

def build_alive2_select_undef_poison_air(
    *,
    dtype: str = "i32",
    mode: str = "poison_arm",
    fn_name: str = "alive2_select_undef_poison",
) -> str:
    """Build an AIR/LLVM IR test snippet exercising Alive2 `BugList.md` `select` undef/poison rules.

    Supported `mode` values:
    - `"poison_arm"`: `select i1 %cond, T %x, T poison` (non-selected poison arm must NOT poison result)
    - `"poison_cond"`: `select i1 poison, T %x, T %y` (poison condition poisons result even when x == y)
    - `"undef_cond"`: `select i1 undef, T %x, T %y` (undef condition picks one arm without propagating poison)
    - `"undef_arm"`: `select i1 %cond, T undef, T %y` (undef non-selected arm)
    """
    if mode == "poison_arm":
        sel = f"  %res = select i1 %cond, {dtype} %x, {dtype} poison"
    elif mode == "poison_cond":
        sel = f"  %res = select i1 poison, {dtype} %x, {dtype} %x"
    elif mode == "undef_cond":
        sel = f"  %res = select i1 undef, {dtype} %x, {dtype} %y"
    elif mode == "undef_arm":
        sel = f"  %res = select i1 %cond, {dtype} undef, {dtype} %y"
    else:
        raise ValueError(f"unknown select mode: {mode!r}")

    return "\n".join([
        f"; Alive2 BugList.md select undef/poison test ({mode})",
        f"define void @{fn_name}(ptr addrspace(1) %in_x, ptr addrspace(1) %in_y, "
        "ptr addrspace(1) %out, i1 %cond) {",
        "entry:",
        f"  %x = load {dtype}, ptr addrspace(1) %in_x, align 4",
        f"  %y = load {dtype}, ptr addrspace(1) %in_y, align 4",
        sel,
        f"  store {dtype} %res, ptr addrspace(1) %out, align 4",
        "  ret void",
        "}",
        "",
    ])


def build_alive2_shufflevector_undef_poison_air(
    *,
    elem_ty: str = "i32",
    lanes: int = 4,
    mask: Sequence[int | str] | None = None,
    fn_name: str = "alive2_shufflevector_undef_poison",
) -> str:
    """Build an AIR/LLVM IR test snippet exercising Alive2 `shufflevector` undef/poison mask lanes."""
    if lanes < 2:
        raise ValueError("lanes must be >= 2")
    if mask is None:
        raw_mask: list[int | str] = [0, "poison", lanes, "undef"]
        while len(raw_mask) < lanes:
            raw_mask.append(len(raw_mask) % (2 * lanes))
        raw_mask = raw_mask[:lanes]
    else:
        raw_mask = list(mask)
    if not raw_mask:
        raise ValueError("mask must be non-empty")

    vec_in = f"<{lanes} x {elem_ty}>"
    vec_out = f"<{len(raw_mask)} x {elem_ty}>"
    mask_elems = ", ".join(f"i32 {m}" for m in raw_mask)
    mask_ty = f"<{len(raw_mask)} x i32>"

    return "\n".join([
        "; Alive2 BugList.md shufflevector undef/poison lane mask test",
        f"define void @{fn_name}(ptr addrspace(1) %in_a, ptr addrspace(1) %in_b, ptr addrspace(1) %out) {{",
        "entry:",
        f"  %a = load {vec_in}, ptr addrspace(1) %in_a, align 16",
        f"  %b = load {vec_in}, ptr addrspace(1) %in_b, align 16",
        f"  %shuf = shufflevector {vec_in} %a, {vec_in} %b, {mask_ty} <{mask_elems}>",
        f"  store {vec_out} %shuf, ptr addrspace(1) %out, align 16",
        "  ret void",
        "}",
        "",
    ])


def build_alive2_gep_inbounds_poison_air(
    *,
    elem_ty: str = "float",
    addrspace: int = 1,
    index: int | str = "poison",
    use_freeze: bool = False,
    fn_name: str = "alive2_gep_inbounds_poison",
) -> str:
    """Build an AIR/LLVM IR test snippet exercising Alive2 `getelementptr inbounds` poison rules."""
    idx_str = str(index)
    body = [
        f"  %p = getelementptr inbounds {elem_ty}, ptr addrspace({addrspace}) %base, i64 {idx_str}",
    ]
    ptr_reg = "%p"
    if use_freeze:
        body.append(f"  %pf = freeze ptr addrspace({addrspace}) %p")
        ptr_reg = "%pf"
    body.append(f"  %v = load {elem_ty}, ptr addrspace({addrspace}) {ptr_reg}, align 4")
    body.append(f"  store {elem_ty} %v, ptr addrspace({addrspace}) %out, align 4")
    return "\n".join([
        f"; Alive2 BugList.md getelementptr inbounds poison test (index={idx_str})",
        f"define void @{fn_name}(ptr addrspace({addrspace}) %base, ptr addrspace({addrspace}) %out) {{",
        "entry:",
        *body,
        "  ret void",
        "}",
        "",
    ])


def build_alive2_snippets() -> dict[str, str]:
    """Return the canonical Alive2 `BugList.md` `undef`/`poison` AIR snippet bundle."""
    return {
        "select": build_alive2_select_undef_poison_air(),
        "shufflevector": build_alive2_shufflevector_undef_poison_air(),
        "gep_inbounds": build_alive2_gep_inbounds_poison_air(),
    }
