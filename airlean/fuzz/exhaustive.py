"""Exhaustive 16-bit float (float16 / bfloat16) sweep mode.

* Unary ops (`unary`, `unary_exact`): evaluates all 65,536 bit patterns (`0x0000..0xFFFF`) in
  one launch per (op, dtype).
* Binary ops (`binary`): evaluates the full Cartesian product of curated special, boundary,
  subnormal, overflow-edge, and normal values of `float16` / `bfloat16` in one launch per
  (op, dtype).

Every mismatch goes through the existing `evaluate` + `Triage` gate (`verdictcheck` +
`fuzzcheck`). Invoked via `airlean dev fuzz --oracle exhaustive` or
`python -m airlean.fuzz.runner --oracle exhaustive`.
"""
from __future__ import annotations

import json
import os
import time
import zlib

import numpy as np

from . import dtypes as D
from .core import Case, evaluate
from .triage import Triage, candidate, soft

HALF_DTYPES = ("float16", "bfloat16")
UNARY_FAMILIES = ("unary", "unary_exact")
BINARY_FAMILIES = ("binary",)
SPECIAL_FAMILIES = ("special",)
PROMOTE_FAMILIES = ("promote",)

_LDEXP_EXPS = np.array([-30, -16, -15, -2, -1, 0, 1, 2, 14, 15, 16, 30, 128], dtype=np.int32)
_INT32_SPECIALS = np.array([-2**31, -1000, -7, -1, 0, 1, 7, 1000, 2**31 - 1], dtype=np.int32)


def all_fp16(dtype: str) -> np.ndarray:
    """Host storage array holding every one of the 65,536 bit patterns of `float16` or
    `bfloat16` (`0x0000..0xFFFF`)."""
    if dtype == "float16":
        return np.arange(65536, dtype=np.uint16).view(np.float16).copy()
    if dtype == "bfloat16":
        u32 = np.arange(65536, dtype=np.uint32) << np.uint32(16)
        return u32.view(np.float32).copy()
    raise ValueError(f"exhaustive 16-bit sweep supports float16/bfloat16, got {dtype!r}")


def _special_axis_bits(dtype: str) -> np.ndarray:
    """Curated 16-bit bit patterns covering zeros, subnormals, normal boundaries, powers of 2,
    small/large normals, max finite, infinities, and quiet/signaling NaNs (both signs)."""
    if dtype == "float16":
        # +0, min subnormal, mid subnormal, max subnormal, min normal, next, 0.25, 0.5,
        # nextafter(1,-inf), 1.0, nextafter(1,+inf), 1.5, 2.0, 3.0, pi~3.14, 10.0, 100.0,
        # 1024.0, 32768.0, max_finite-ulp, max_finite, +inf, qNaN, sNaN, non-canon NaN
        pos = [
            0x0000, 0x0001, 0x0002, 0x0200, 0x03FF,
            0x0400, 0x0401, 0x3400, 0x3800, 0x3BFF,
            0x3C00, 0x3C01, 0x3E00, 0x4000, 0x4200,
            0x4248, 0x4900, 0x5640, 0x6400, 0x7800,
            0x7BFE, 0x7BFF, 0x7C00, 0x7C01, 0x7E00, 0x7FFF,
        ]
    elif dtype == "bfloat16":
        pos = [
            0x0000, 0x0001, 0x0002, 0x0040, 0x007F,
            0x0080, 0x0081, 0x3E80, 0x3F00, 0x3F7F,
            0x3F80, 0x3F81, 0x3FC0, 0x4000, 0x4040,
            0x4049, 0x4120, 0x42C8, 0x4480, 0x4700,
            0x7F7E, 0x7F7F, 0x7F80, 0x7F81, 0x7FC0, 0x7FFF,
        ]
    else:
        raise ValueError(f"unsupported 16-bit float dtype: {dtype!r}")
    both = pos + [b | 0x8000 for b in pos]
    return np.array(both, dtype=np.uint16)


def special_grid_fp16(dtype: str) -> tuple[np.ndarray, np.ndarray]:
    """2D `(K, K)` Cartesian product `(X, Y)` of all curated special/boundary 16-bit values."""
    bits = _special_axis_bits(dtype)
    if dtype == "float16":
        vals = bits.view(np.float16)
    else:
        vals = (bits.astype(np.uint32) << np.uint32(16)).view(np.float32)
    k = len(vals)
    x = np.broadcast_to(vals[:, None], (k, k)).copy()
    y = np.broadcast_to(vals[None, :], (k, k)).copy()
    return x, y


def _case_seed(lib: str, op: str, dtype: str, kind: str) -> int:
    return zlib.crc32(f"{lib}:{op}:{dtype}:{kind}".encode()) & 0x7FFFFFFF


def _special_cases(spec, avail: list[str]) -> list[tuple]:
    """Exhaustive 16-bit cases for `special` family ops (unary 65,536 sweep, binary special grid,
    mixed-type `ldexp`, and integer `true_divide_int`)."""
    from . import gen as G

    sample = spec.gen(G.Ctx(np.random.default_rng(0), spec.lib))
    keys = tuple(sorted(sample.inputs.keys()))
    params = dict(sample.params or {})
    out = []
    if keys == ("x",):
        for d in avail:
            x = all_fp16(d)
            out.append((spec, Case(
                spec.name, spec.lib, d, {"x": x}, params=params,
                tag=f"exhaustive-special-unary-{d}",
                seed=_case_seed(spec.lib, spec.name, d, "special-unary"),
            )))
    elif keys == ("x", "y"):
        dx, dy = sample.dt("x"), sample.dt("y")
        if dx not in D.FLOATS and dy not in D.FLOATS:
            k = len(_INT32_SPECIALS)
            gx = np.broadcast_to(_INT32_SPECIALS[:, None], (k, k)).copy()
            gy = np.broadcast_to(_INT32_SPECIALS[None, :], (k, k)).copy()
            out.append((spec, Case(
                spec.name, spec.lib, dx, {"x": gx, "y": gy},
                dtypes={"x": dx, "y": dy}, params=params,
                tag="exhaustive-special-int",
                seed=_case_seed(spec.lib, spec.name, dx, "special-int"),
            )))
        elif dy not in D.FLOATS:
            for d in avail:
                bits = _special_axis_bits(d)
                vals = bits.view(np.float16) if d == "float16" else (bits.astype(np.uint32) << np.uint32(16)).view(np.float32)
                gx = np.broadcast_to(vals[:, None], (len(vals), len(_LDEXP_EXPS))).copy()
                gy = np.broadcast_to(_LDEXP_EXPS[None, :], (len(vals), len(_LDEXP_EXPS))).astype(D.storage_np(dy)).copy()
                out.append((spec, Case(
                    spec.name, spec.lib, d, {"x": gx, "y": gy},
                    dtypes={"y": dy}, params=params,
                    tag=f"exhaustive-special-mixed-{d}",
                    seed=_case_seed(spec.lib, spec.name, d, "special-mixed"),
                )))
        else:
            for d in avail:
                x, y = special_grid_fp16(d)
                out.append((spec, Case(
                    spec.name, spec.lib, d, {"x": x, "y": y}, params=params,
                    tag=f"exhaustive-special-binary-{d}",
                    seed=_case_seed(spec.lib, spec.name, d, "special-binary"),
                )))
    return out


def _promote_cases(spec, avail: list[str]) -> list[tuple]:
    """Exhaustive 16-bit mixed-dtype promotion cases (`promote_*` ops)."""
    from . import gen as G

    sample = spec.gen(G.Ctx(np.random.default_rng(0), spec.lib))
    keys = tuple(sorted(sample.inputs.keys()))
    out = []
    for d in avail:
        x, y_raw = special_grid_fp16(d)
        with np.errstate(invalid="ignore"):
            y32 = y_raw.astype(np.float32)
        if keys == ("cond", "x", "y"):
            cond = ((np.arange(x.shape[0])[:, None] + np.arange(x.shape[1])[None, :]) % 2 == 0)
            out.append((spec, Case(
                spec.name, spec.lib, "float32", {"cond": cond, "x": x, "y": y32},
                dtypes={"cond": "bool", "x": d, "y": "float32"},
                tag=f"exhaustive-promote-{d}",
                seed=_case_seed(spec.lib, spec.name, d, "promote"),
            )))
        elif keys == ("x", "y"):
            params = dict(sample.params or {})
            if "mode" in params:
                params["mode"] = "tensor"
            out.append((spec, Case(
                spec.name, spec.lib, "float32", {"x": x, "y": y32},
                dtypes={"x": d, "y": "float32"}, params=params,
                tag=f"exhaustive-promote-{d}",
                seed=_case_seed(spec.lib, spec.name, d, "promote"),
            )))
    return out


def cases_for(specs, dtypes=HALF_DTYPES) -> list[tuple]:
    """Build exhaustive 16-bit float `(OpSpec, Case)` pairs for all unary, binary, special, and
    promote specs."""
    out = []
    for spec in specs:
        avail = [d for d in dtypes if d in spec.dtypes and d in D.FLOATS]
        if not avail:
            continue
        if spec.family in UNARY_FAMILIES:
            for d in avail:
                x = all_fp16(d)
                c = Case(
                    spec.name, spec.lib, d, {"x": x},
                    tag=f"exhaustive-unary-{d}",
                    seed=_case_seed(spec.lib, spec.name, d, "unary"),
                )
                out.append((spec, c))
        elif spec.family in BINARY_FAMILIES:
            for d in avail:
                x, y = special_grid_fp16(d)
                c = Case(
                    spec.name, spec.lib, d, {"x": x, "y": y},
                    tag=f"exhaustive-binary-{d}",
                    seed=_case_seed(spec.lib, spec.name, d, "binary"),
                )
                out.append((spec, c))
        elif spec.family in SPECIAL_FAMILIES:
            out.extend(_special_cases(spec, avail))
        elif spec.family in PROMOTE_FAMILIES:
            out.extend(_promote_cases(spec, avail))
    return out


def run(lib: str, specs: list, *, outdir: str, tag: str = "", log=print,
        budget_s: float = 600.0, dtypes=HALF_DTYPES, dev: str = "gpu") -> list[dict]:
    """Run exhaustive float16/bfloat16 cases for `specs` through `evaluate` + `Triage`."""
    os.makedirs(outdir, exist_ok=True)
    tri = Triage(outdir, log=log)
    fpath = os.path.join(outdir, f"findings{tag}.jsonl")
    t_end = time.time() + budget_s
    recs = []
    pairs = cases_for(specs, dtypes=dtypes)
    log(f"exhaustive 16-bit sweep ({lib}): {len(pairs)} case(s) across {', '.join(dtypes)}")
    from airlean.lean import seal

    from .runner import finalize_fuzz_record
    with seal.ensure_session() as (seal_log, _owned):
        for spec, case in pairs:
            if time.time() >= t_end:
                break
            res = evaluate(spec, case, dev=dev, sentinel=(dev == "gpu"))
            if res.error or candidate(res.mismatches) or soft(res.mismatches):
                rec = tri.run(spec, case, res)
                if rec is not None:
                    finalize_fuzz_record(rec, seal_log, source="fuzz")
                    recs.append(rec)
                    with open(fpath, "a") as fh:
                        fh.write(json.dumps(rec, default=str) + "\n")
    return recs
