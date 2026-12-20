"""Bridge `airsmith` MSL programs through `mx.fast.metal_kernel` and `torch.mps.compile_shader`.

Translates a base `airsmith` kernel (`ext=False, more=False`) into the body format accepted by
`mx.fast.metal_kernel`, runs the same kernel and inputs through both `torch.mps.compile_shader`
and `mx.fast.metal_kernel`, and compares outputs. (Dev-only module, excluded from shipped wheels.)
"""
from __future__ import annotations

import numpy as np


def airsmith_to_mlx_source(src: str) -> str:
    """Extract the body of a base `airsmith` kernel (`kernel void k(...) { ... }`) and bind
    `gid`, `lid`, `tgn`, `lane` from `mx.fast.metal_kernel`'s built-in thread attributes."""
    marker = ") {\n"
    if marker not in src:
        raise ValueError("airsmith kernel header not found")
    body = src.split(marker, 1)[1]
    end = body.rfind("\n}")
    if end < 0:
        raise ValueError("airsmith kernel closing brace not found")
    body = body[:end]
    preamble = (
        "  uint gid = thread_position_in_grid.x;\n"
        "  uint lid = thread_position_in_threadgroup.x;\n"
        "  uint tgn = threads_per_threadgroup.x;\n"
        "  uint lane = thread_index_in_simdgroup;\n"
    )
    return preamble + body + "\n"


def run_via_compile_shader(src: str, inputs: list[np.ndarray], n: int, tg: int,
                           vars_cnt: dict[str, int]) -> dict[str, np.ndarray]:
    """Compile and execute an `airsmith` program through `torch.mps.compile_shader`."""
    import torch

    u, i, f, h = inputs
    lib = torch.mps.compile_shader(src)
    tu = torch.tensor(np.ascontiguousarray(u, dtype=np.uint32).view(np.int32), device="mps", dtype=torch.int32)
    ti = torch.tensor(np.ascontiguousarray(i, dtype=np.int32), device="mps", dtype=torch.int32)
    tf = torch.tensor(np.ascontiguousarray(f, dtype=np.float32), device="mps", dtype=torch.float32)
    th = torch.tensor(np.ascontiguousarray(h, dtype=np.float16), device="mps", dtype=torch.float16)

    ou = torch.zeros(n * vars_cnt["u"], device="mps", dtype=torch.int32)
    oi = torch.zeros(n * vars_cnt["i"], device="mps", dtype=torch.int32)
    of = torch.zeros(n * vars_cnt["f"], device="mps", dtype=torch.float32)
    oh = torch.zeros(n * vars_cnt["h"], device="mps", dtype=torch.float16)

    lib.k(tu, ti, tf, th, ou, oi, of, oh, threads=(n, 1, 1), group_size=(tg, 1, 1))
    torch.mps.synchronize()
    return {
        "ou": ou.cpu().numpy().view(np.uint32),
        "oi": oi.cpu().numpy(),
        "of": of.cpu().numpy(),
        "oh": oh.cpu().numpy(),
    }


def run_via_mlx_metal_kernel(src: str, inputs: list[np.ndarray], n: int, tg: int,
                             vars_cnt: dict[str, int], *, name: str = "airsmith_k") -> dict[str, np.ndarray]:
    """Compile and execute an `airsmith` program through `mx.fast.metal_kernel`."""
    import mlx.core as mx

    u, i, f, h = inputs
    body = airsmith_to_mlx_source(src)
    mk = mx.fast.metal_kernel(
        name=name,
        input_names=["iu", "ii", "ff", "hh"],
        output_names=["ou", "oi", "of", "oh"],
        source=body,
    )
    mu, mi, mf, mh = mk(
        inputs=[
            mx.array(np.ascontiguousarray(u, dtype=np.uint32)),
            mx.array(np.ascontiguousarray(i, dtype=np.int32)),
            mx.array(np.ascontiguousarray(f, dtype=np.float32)),
            mx.array(np.ascontiguousarray(h, dtype=np.float16)),
        ],
        grid=(n, 1, 1),
        threadgroup=(tg, 1, 1),
        output_shapes=[
            (n * vars_cnt["u"],),
            (n * vars_cnt["i"],),
            (n * vars_cnt["f"],),
            (n * vars_cnt["h"],),
        ],
        output_dtypes=[mx.uint32, mx.int32, mx.float32, mx.float16],
    )
    mx.eval(mu, mi, mf, mh)
    mx.synchronize()
    return {
        "ou": np.array(mu, dtype=np.uint32),
        "oi": np.array(mi, dtype=np.int32),
        "of": np.array(mf, dtype=np.float32),
        "oh": np.array(mh, dtype=np.float16),
    }


def compare_custom_apis(src: str, inputs: list[np.ndarray], n: int, tg: int,
                        vars_cnt: dict[str, int], *, name: str = "airsmith_k") -> dict:
    """Run an `airsmith` program through both `torch.mps.compile_shader` and `mx.fast.metal_kernel`
    and compare integer outputs bit-for-bit and float outputs for NaN/finite consistency."""
    t_out = run_via_compile_shader(src, inputs, n, tg, vars_cnt)
    m_out = run_via_mlx_metal_kernel(src, inputs, n, tg, vars_cnt, name=name)
    diffs = {}
    for k in ("ou", "oi"):
        if not np.array_equal(t_out[k], m_out[k]):
            diffs[k] = int(np.sum(t_out[k] != m_out[k]))
    for k in ("of", "oh"):
        a = t_out[k].astype(np.float64)
        b = m_out[k].astype(np.float64)
        nan_mm = int(np.sum(np.isnan(a) != np.isnan(b)))
        fin = np.isfinite(a) & np.isfinite(b)
        af, bf = a[fin], b[fin]
        tol = (1e-4 if k == "of" else 1e-2) * np.maximum(np.maximum(np.abs(af), np.abs(bf)), 1.0)
        val_mm = int(np.sum(np.abs(af - bf) > tol))
        if nan_mm or val_mm:
            diffs[k] = {"nan_mismatch": nan_mm, "val_mismatch": val_mm}
    return {"ok": not diffs, "diffs": diffs}
