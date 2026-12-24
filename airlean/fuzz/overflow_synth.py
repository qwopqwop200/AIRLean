"""Closed-loop strided-view synthesizer for 32-bit index/offset overflow probes (dev-only)."""
from __future__ import annotations

import argparse
import json
import math
import sys
from dataclasses import asdict, dataclass
from typing import Any

INT32_MAX: int = (1 << 31) - 1
UINT32_MAX: int = (1 << 32) - 1
TWO_GIB: int = 1 << 31

DTYPE_BYTES: dict[str, int] = {
    "bool": 1, "int8": 1, "uint8": 1,
    "float16": 2, "bfloat16": 2, "int16": 2, "uint16": 2,
    "float32": 4, "int32": 4, "uint32": 4,
    "float64": 8, "int64": 8,
}


def numel(dims: tuple[int, ...] | list[int]) -> int:
    acc = 1
    for d in dims:
        if d < 0:
            raise ValueError(f"negative dimension extent: {d}")
        acc *= d
    return acc


def max_reachable_elem_offset(dims: tuple[int, ...] | list[int], strides: tuple[int, ...] | list[int]) -> int:
    if len(dims) != len(strides):
        raise ValueError(f"rank mismatch: len(dims)={len(dims)} != len(strides)={len(strides)}")
    return 0 if numel(dims) == 0 else sum((d - 1) * abs(s) for d, s in zip(dims, strides, strict=True))


def max_reachable_offset(
    dims: tuple[int, ...] | list[int], strides: tuple[int, ...] | list[int], elem_bytes: int
) -> int:
    if elem_bytes < 0:
        raise ValueError(f"negative elem_bytes: {elem_bytes}")
    return max_reachable_elem_offset(dims, strides) * elem_bytes


def required_backing_bytes(
    dims: tuple[int, ...] | list[int],
    strides: tuple[int, ...] | list[int],
    elem_bytes: int,
    base_offset_elems: int = 0,
) -> int:
    if numel(dims) == 0:
        return max(elem_bytes, 0)
    return (max(base_offset_elems, 0) + max_reachable_elem_offset(dims, strides) + 1) * elem_bytes


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0 or n % 3 == 0:
        return n in (2, 3)
    limit = math.isqrt(n)
    k = 5
    while k <= limit:
        if n % k == 0 or n % (k + 2) == 0:
            return False
        k += 6
    return True


def next_prime(n: int) -> int:
    cand = max(2, n)
    if cand == 2:
        return 2
    cand |= 1
    while not _is_prime(cand):
        cand += 2
    return cand


def prev_prime(n: int) -> int:
    if n < 2:
        raise ValueError(f"no prime <= {n}")
    if n == 2:
        return 2
    cand = n if n % 2 == 1 else n - 1
    while cand >= 3 and not _is_prime(cand):
        cand -= 2
    return cand if cand >= 3 else 2


@dataclass(frozen=True)
class WrapWitness:
    source: str
    dims: tuple[int, ...]
    strides: tuple[int, ...]
    elem_bytes: int = 2
    numel_limit: int = INT32_MAX
    offset_limit: int = INT32_MAX
    op_hint: str = "as_strided"
    wrap_site: str = ""

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> WrapWitness:
        eb = int(data.get("elem_bytes", 2))
        lim_raw = data.get("offset_limit", INT32_MAX)
        off_lim = (
            (UINT32_MAX if lim_raw.lower() in ("uint32", "u32") else INT32_MAX)
            if isinstance(lim_raw, str)
            else int(lim_raw)
        )
        if "dims" in data and "strides" in data:
            dims, strides = tuple(int(x) for x in data["dims"]), tuple(int(x) for x in data["strides"])
        else:
            mult = max(1, int(data.get("mult", data.get("rows", 2) - 1)))
            stride = int(data.get("stride", off_lim // max(1, mult * eb) + 1))
            dims, strides = (mult + 1, max(1, int(data.get("width", 1)))), (stride, 1)
        return cls(
            source=str(data.get("source", "width-guard")), dims=dims, strides=strides, elem_bytes=eb,
            numel_limit=int(data.get("numel_limit", INT32_MAX)), offset_limit=off_lim,
            op_hint=str(data.get("op_hint", "as_strided")), wrap_site=str(data.get("wrap_site", "")),
        )


@dataclass(frozen=True)
class StridedProbe:
    name: str
    family: str
    dtype: str
    elem_bytes: int
    dims: tuple[int, ...]
    strides: tuple[int, ...]
    control_strides: tuple[int, ...]
    base_offset_elems: int
    offset_limit: int
    numel_val: int
    max_offset_bytes: int
    control_max_offset_bytes: int
    backing_bytes: int
    expects_overflow: bool
    op_hint: str = "as_strided"
    note: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _control_strides_for(
    dims: tuple[int, ...], strides: tuple[int, ...], elem_bytes: int, offset_limit: int
) -> tuple[int, ...]:
    if numel(dims) == 0 or elem_bytes <= 0:
        return strides
    cur = max_reachable_offset(dims, strides, elem_bytes)
    if cur <= offset_limit:
        return strides
    contribs = [(d - 1) * abs(s) * elem_bytes for d, s in zip(dims, strides, strict=True)]
    dom = max(range(len(dims)), key=contribs.__getitem__)
    budget = max(0, offset_limit - (cur - contribs[dom]))
    out = list(strides)
    out[dom] = (-1 if strides[dom] < 0 else 1) * (budget // max(1, (dims[dom] - 1) * elem_bytes))
    if max_reachable_offset(dims, tuple(out), elem_bytes) > offset_limit:
        contig, acc = [], 1
        for d in reversed(dims):
            contig.append(acc)
            acc *= max(1, d)
        return tuple(reversed(contig))
    return tuple(out)


def _make_probe(
    *, name: str, family: str, dtype: str, dims: tuple[int, ...], strides: tuple[int, ...],
    offset_limit: int, expects_overflow: bool, control_strides: tuple[int, ...] | None = None,
    op_hint: str = "as_strided", note: str = "",
) -> StridedProbe:
    eb = DTYPE_BYTES.get(dtype, 2)
    ctrl = control_strides if control_strides is not None else _control_strides_for(dims, strides, eb, offset_limit)
    n = numel(dims)
    neg_shift = sum((d - 1) * (-s) for d, s in zip(dims, strides, strict=True) if s < 0 and n > 0)
    return StridedProbe(
        name=name, family=family, dtype=dtype, elem_bytes=eb, dims=dims, strides=strides,
        control_strides=ctrl, base_offset_elems=neg_shift, offset_limit=offset_limit, numel_val=n,
        max_offset_bytes=max_reachable_offset(dims, strides, eb),
        control_max_offset_bytes=max_reachable_offset(dims, ctrl, eb),
        backing_bytes=required_backing_bytes(dims, strides, eb),
        expects_overflow=expects_overflow, op_hint=op_hint, note=note,
    )


def synth_from_wrap_witness(
    witness: dict[str, Any] | WrapWitness, *, dtype: str = "float16", max_gb: float = 4.5
) -> list[StridedProbe]:
    w = witness if isinstance(witness, WrapWitness) else WrapWitness.from_dict(witness)
    eb = w.elem_bytes
    if dtype not in DTYPE_BYTES or DTYPE_BYTES[dtype] != eb:
        dtype = {1: "uint8", 2: "float16", 4: "float32", 8: "float64"}.get(eb, dtype)
    max_bytes = int(max_gb * (1 << 30))
    n = numel(w.dims)
    expects = n > 0 and n <= w.numel_limit and max_reachable_offset(w.dims, w.strides, eb) > w.offset_limit
    exact = _make_probe(
        name=f"witness_{w.source}_{'_'.join(map(str, w.dims))}", family="witness_exact", dtype=dtype,
        dims=w.dims, strides=w.strides, offset_limit=w.offset_limit, expects_overflow=expects,
        op_hint=w.op_hint, note=f"direct synthesis from {w.source} ({w.wrap_site or 'width-guard'})",
    )
    probes = [exact] if exact.backing_bytes <= max_bytes else []
    if n > 0 and any(d > 1 for d in w.dims):
        dom = max(range(len(w.dims)), key=lambda i: (w.dims[i] - 1) * max(1, abs(w.strides[i])))
        span = (w.dims[dom] - 1) * eb
        if span > 0:
            p_trig = next_prime(w.offset_limit // span + 1)
            p_ctrl = prev_prime(max(2, w.offset_limit // span)) if w.offset_limit // span >= 2 else 1
            sign = -1 if w.strides[dom] < 0 else 1
            ps, pcs = list(w.strides), list(exact.control_strides)
            ps[dom], pcs[dom] = sign * p_trig, sign * p_ctrl
            prime = _make_probe(
                name=f"witness_prime_{w.source}_{'_'.join(map(str, w.dims))}", family="prime_stride",
                dtype=dtype, dims=w.dims, strides=tuple(ps), control_strides=tuple(pcs),
                offset_limit=w.offset_limit,
                expects_overflow=(max_reachable_offset(w.dims, tuple(ps), eb) > w.offset_limit and n <= w.numel_limit),
                op_hint=w.op_hint, note=f"prime-stride perturbation (trigger={p_trig}, control={p_ctrl})",
            )
            if prime.backing_bytes <= max_bytes:
                probes.append(prime)
    return probes


def synth_edge_probes(
    *, dtype: str = "float16", limit: int = INT32_MAX, max_gb: float = 4.5
) -> list[StridedProbe]:
    if dtype not in DTYPE_BYTES:
        raise ValueError(f"unsupported dtype: {dtype}")
    eb, max_bytes = DTYPE_BYTES[dtype], int(max_gb * (1 << 30))
    m1, m3 = limit // eb + 1, limit // (3 * eb) + 1
    p1, c1 = next_prime(m1), prev_prime(max(2, limit // eb))
    p3, c3 = next_prime(m3), prev_prime(max(2, (limit - 63 * eb) // (3 * eb)))
    specs = [
        ("zero_dim_2d", "zero_dim", (0, 4), (m1, 1), (1, 1), False, "empty tensor"),
        ("zero_dim_inner", "zero_dim", (4, 0, 8), (m3, 8, 1), (8, 8, 1), False, "inner zero dim"),
        ("one_elem_1d", "one_elem", (1,), (p1,), (1,), False, "1-elem view"),
        ("one_elem_3d", "one_elem", (1, 1, 1), (p1, p3, 7), (1, 1, 1), False, "3D singleton"),
        ("prime_stride_2x1", "prime_stride", (2, 1), (p1, 1), (c1, 1), True, f"prime stride {p1}"),
        ("prime_stride_4x64", "prime_stride", (4, 64), (p3, 1), (c3, 1), True, f"4x64 prime stride {p3}"),
        ("gt_2gib_tiny_numel", "gt_2gib_strided", (2, 8), (TWO_GIB // eb + 16, 1), None, True, "numel=16 >2GiB"),
        ("gt_2gib_3d_batch", "gt_2gib_strided", (2, 4, 8), (TWO_GIB // eb + 32, 8, 1), None, True, "3D >2GiB"),
        ("neg_stride_2x8", "negative_stride", (2, 8), (-(m1 + 1), 1), None, True, "negative stride"),
    ]
    cands = [
        _make_probe(
            name=f"{nm}_{dtype}", family=fam, dtype=dtype, dims=d, strides=st,
            control_strides=cst, offset_limit=limit, expects_overflow=exp, note=nt,
        )
        for nm, fam, d, st, cst, exp, nt in specs
    ]
    return [p for p in cands if p.backing_bytes <= max_bytes]


def validate_probe(probe: StridedProbe) -> bool:
    if len(probe.dims) != len(probe.strides) or len(probe.dims) != len(probe.control_strides) or probe.elem_bytes <= 0:
        return False
    if numel(probe.dims) != probe.numel_val:
        return False
    if max_reachable_offset(probe.dims, probe.strides, probe.elem_bytes) != probe.max_offset_bytes:
        return False
    if max_reachable_offset(probe.dims, probe.control_strides, probe.elem_bytes) != probe.control_max_offset_bytes:
        return False
    if probe.expects_overflow:
        return (
            probe.numel_val > 0
            and probe.max_offset_bytes > probe.offset_limit
            and probe.control_max_offset_bytes <= probe.offset_limit
        )
    return probe.max_offset_bytes <= probe.offset_limit


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Synthesize as_strided overflow probes.")
    ap.add_argument("--dtype", default="float16", choices=sorted(DTYPE_BYTES))
    ap.add_argument("--limit", choices=("int32", "uint32"), default="int32")
    ap.add_argument("--max-gb", type=float, default=4.5)
    ap.add_argument("--witness-json", type=str, default="")
    args = ap.parse_args(argv)
    limit = UINT32_MAX if args.limit == "uint32" else INT32_MAX
    probes: list[StridedProbe] = []
    if args.witness_json:
        data = json.loads(open(args.witness_json, encoding="utf-8").read())
        for item in (data if isinstance(data, list) else [data]):
            probes.extend(synth_from_wrap_witness(item, dtype=args.dtype, max_gb=args.max_gb))
    else:
        probes.extend(synth_edge_probes(dtype=args.dtype, limit=limit, max_gb=args.max_gb))
    for p in probes:
        sys.stdout.write(json.dumps(p.to_dict()) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
