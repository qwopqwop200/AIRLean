"""Closed-loop strided-view synthesizer for 32-bit index/offset overflow probes.

Maps `Overflow/Search` (`lean/AIRLean/Overflow/Search.lean`) and `WidthGuard`
(`lean/AIRLean/Overflow/WidthGuard.lean`) wrap witnesses into concrete `as_strided`
shape/stride probe descriptors (`StridedProbe`) covering:

* zero-dim FP-guard views (e.g. `(0, 4)` with huge stride -> `numel == 0`, `max_offset == 0`);
* 1-element FP-guard views (`(1, 1)` with huge stride -> `max_offset == 0`);
* prime-stride views (non-power-of-two strides crossing `INT32_MAX` / `UINT32_MAX`);
* >2 GiB strided views with tiny `numel` (bypassing naive `numel <= INT32_MAX` dispatch guards,
  the MLX #3836 pattern) paired with a control view staying strictly below the 32-bit limit;
* negative-stride views crossing `INT32_MAX` in offset magnitude.

Dev-only searcher module: never emits verdicts on its own. Every probe descriptor carries a
paired control layout so downstream GPU/Lean checkers decide confirmation with zero false
positives.
"""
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
    "bool": 1,
    "int8": 1,
    "uint8": 1,
    "float16": 2,
    "bfloat16": 2,
    "int16": 2,
    "uint16": 2,
    "float32": 4,
    "int32": 4,
    "uint32": 4,
    "float64": 8,
    "int64": 8,
}


def numel(dims: tuple[int, ...] | list[int]) -> int:
    """Product of dimension extents (`numel(()) == 1`, any 0 dim gives 0)."""
    acc = 1
    for d in dims:
        if d < 0:
            raise ValueError(f"negative dimension extent: {d}")
        acc *= d
    return acc


def max_reachable_elem_offset(dims: tuple[int, ...] | list[int], strides: tuple[int, ...] | list[int]) -> int:
    """Maximum reachable linear element offset across all valid indices.

    Returns 0 for empty tensors (`numel == 0`), matching `AIRLean.Overflow.WidthGuard`.
    """
    if len(dims) != len(strides):
        raise ValueError(f"rank mismatch: len(dims)={len(dims)} != len(strides)={len(strides)}")
    if numel(dims) == 0:
        return 0
    return sum((d - 1) * abs(s) for d, s in zip(dims, strides, strict=True))


def max_reachable_offset(
    dims: tuple[int, ...] | list[int],
    strides: tuple[int, ...] | list[int],
    elem_bytes: int,
) -> int:
    """Maximum reachable byte offset `max_reachable_elem_offset(dims, strides) * elem_bytes`."""
    if elem_bytes < 0:
        raise ValueError(f"negative elem_bytes: {elem_bytes}")
    return max_reachable_elem_offset(dims, strides) * elem_bytes


def required_backing_bytes(
    dims: tuple[int, ...] | list[int],
    strides: tuple[int, ...] | list[int],
    elem_bytes: int,
    base_offset_elems: int = 0,
) -> int:
    """Minimum contiguous backing buffer size in bytes needed to safely host `as_strided`."""
    if numel(dims) == 0:
        return max(elem_bytes, 0)
    span_elems = max_reachable_elem_offset(dims, strides) + 1
    return (max(base_offset_elems, 0) + span_elems) * elem_bytes


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    limit = math.isqrt(n)
    k = 5
    while k <= limit:
        if n % k == 0 or n % (k + 2) == 0:
            return False
        k += 6
    return True


def next_prime(n: int) -> int:
    """Smallest prime `>= n`."""
    cand = max(2, n)
    if cand == 2:
        return 2
    if cand % 2 == 0:
        cand += 1
    while not _is_prime(cand):
        cand += 2
    return cand


def prev_prime(n: int) -> int:
    """Largest prime `<= n` (raises if `n < 2`)."""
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
    """Normalized wrap/width-guard witness from `Overflow/Search` or `WidthGuard`."""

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
        """Parse a witness dict from `WidthGuard.witnessJson` or `Overflow/Search` output."""
        elem_bytes = int(data.get("elem_bytes", 2))
        limit_raw = data.get("offset_limit", INT32_MAX)
        if isinstance(limit_raw, str):
            offset_limit = UINT32_MAX if limit_raw.lower() in ("uint32", "u32") else INT32_MAX
        else:
            offset_limit = int(limit_raw)
        numel_limit = int(data.get("numel_limit", INT32_MAX))
        if "dims" in data and "strides" in data:
            dims = tuple(int(x) for x in data["dims"])
            strides = tuple(int(x) for x in data["strides"])
        else:
            # Overflow/Search wrap record fallback: synthesize from (mult, stride) or (rows, cols)
            mult = max(1, int(data.get("mult", data.get("rows", 2) - 1)))
            stride = int(data.get("stride", offset_limit // max(1, mult * elem_bytes) + 1))
            width = max(1, int(data.get("width", 1)))
            dims = (mult + 1, width)
            strides = (stride, 1)
        return cls(
            source=str(data.get("source", "width-guard")),
            dims=dims,
            strides=strides,
            elem_bytes=elem_bytes,
            numel_limit=numel_limit,
            offset_limit=offset_limit,
            op_hint=str(data.get("op_hint", "as_strided")),
            wrap_site=str(data.get("wrap_site", "")),
        )


@dataclass(frozen=True)
class StridedProbe:
    """Concrete `as_strided` probe descriptor with paired trigger and control views."""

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
    dims: tuple[int, ...],
    strides: tuple[int, ...],
    elem_bytes: int,
    offset_limit: int,
) -> tuple[int, ...]:
    """Scale down the largest-magnitude stride(s) so `max_reachable_offset <= offset_limit`."""
    if numel(dims) == 0 or elem_bytes <= 0:
        return strides
    cur = max_reachable_offset(dims, strides, elem_bytes)
    if cur <= offset_limit:
        return strides
    # Identify the axis contributing the most to max_reachable_offset and clamp it below limit.
    contribs = [(d - 1) * abs(s) * elem_bytes for d, s in zip(dims, strides, strict=True)]
    dom = max(range(len(dims)), key=lambda i: contribs[i])
    other_bytes = cur - contribs[dom]
    budget = max(0, offset_limit - other_bytes)
    factor = max(1, (dims[dom] - 1) * elem_bytes)
    new_mag = budget // factor
    sign = -1 if strides[dom] < 0 else 1
    out = list(strides)
    out[dom] = sign * new_mag
    # If other axes alone still exceed offset_limit, fall back to compact contiguous strides.
    if max_reachable_offset(dims, tuple(out), elem_bytes) > offset_limit:
        contig = []
        acc = 1
        for d in reversed(dims):
            contig.append(acc)
            acc *= max(1, d)
        return tuple(reversed(contig))
    return tuple(out)


def _make_probe(
    *,
    name: str,
    family: str,
    dtype: str,
    dims: tuple[int, ...],
    strides: tuple[int, ...],
    offset_limit: int,
    expects_overflow: bool,
    control_strides: tuple[int, ...] | None = None,
    op_hint: str = "as_strided",
    note: str = "",
) -> StridedProbe:
    elem_bytes = DTYPE_BYTES.get(dtype, 2)
    ctrl = control_strides if control_strides is not None else _control_strides_for(
        dims, strides, elem_bytes, offset_limit
    )
    n = numel(dims)
    max_off = max_reachable_offset(dims, strides, elem_bytes)
    ctrl_off = max_reachable_offset(dims, ctrl, elem_bytes)
    neg_shift = sum((d - 1) * (-s) for d, s in zip(dims, strides, strict=True) if s < 0 and n > 0)
    backing = required_backing_bytes(dims, strides, elem_bytes, base_offset_elems=0)
    return StridedProbe(
        name=name,
        family=family,
        dtype=dtype,
        elem_bytes=elem_bytes,
        dims=dims,
        strides=strides,
        control_strides=ctrl,
        base_offset_elems=neg_shift,
        offset_limit=offset_limit,
        numel_val=n,
        max_offset_bytes=max_off,
        control_max_offset_bytes=ctrl_off,
        backing_bytes=backing,
        expects_overflow=expects_overflow,
        op_hint=op_hint,
        note=note,
    )


def synth_from_wrap_witness(
    witness: dict[str, Any] | WrapWitness,
    *,
    dtype: str = "float16",
    max_gb: float = 4.5,
) -> list[StridedProbe]:
    """Map an `Overflow/Search` or `WidthGuard` witness into concrete `as_strided` probes.

    Produces:
    1. The exact witness shape/stride trigger paired with a bounded control.
    2. A prime-stride perturbation near the witness boundary (if within `max_gb`).
    """
    w = witness if isinstance(witness, WrapWitness) else WrapWitness.from_dict(witness)
    elem_bytes = w.elem_bytes
    if dtype not in DTYPE_BYTES or DTYPE_BYTES[dtype] != elem_bytes:
        dtype = {1: "uint8", 2: "float16", 4: "float32", 8: "float64"}.get(elem_bytes, dtype)

    max_bytes = int(max_gb * (1 << 30))
    n = numel(w.dims)
    off = max_reachable_offset(w.dims, w.strides, elem_bytes)
    expects = n > 0 and n <= w.numel_limit and off > w.offset_limit

    probes: list[StridedProbe] = []
    exact_probe = _make_probe(
        name=f"witness_{w.source}_{'_'.join(map(str, w.dims))}",
        family="witness_exact",
        dtype=dtype,
        dims=w.dims,
        strides=w.strides,
        offset_limit=w.offset_limit,
        expects_overflow=expects,
        op_hint=w.op_hint,
        note=f"direct synthesis from {w.source} ({w.wrap_site or 'width-guard'})",
    )
    if exact_probe.backing_bytes <= max_bytes:
        probes.append(exact_probe)

    # Also synthesize a prime-stride sibling probe for the same rank when non-empty and feasible.
    if n > 0 and len(w.dims) >= 1 and any(d > 1 for d in w.dims):
        dom = max(range(len(w.dims)), key=lambda i: (w.dims[i] - 1) * max(1, abs(w.strides[i])))
        span_mult = (w.dims[dom] - 1) * elem_bytes
        if span_mult > 0:
            min_stride = w.offset_limit // span_mult + 1
            p_trig = next_prime(min_stride)
            p_ctrl = prev_prime(max(2, w.offset_limit // span_mult)) if w.offset_limit // span_mult >= 2 else 1
            sign = -1 if w.strides[dom] < 0 else 1
            p_strides = list(w.strides)
            p_ctrl_strides = list(exact_probe.control_strides)
            p_strides[dom] = sign * p_trig
            p_ctrl_strides[dom] = sign * p_ctrl
            prime_probe = _make_probe(
                name=f"witness_prime_{w.source}_{'_'.join(map(str, w.dims))}",
                family="prime_stride",
                dtype=dtype,
                dims=w.dims,
                strides=tuple(p_strides),
                control_strides=tuple(p_ctrl_strides),
                offset_limit=w.offset_limit,
                expects_overflow=(
                    max_reachable_offset(w.dims, tuple(p_strides), elem_bytes) > w.offset_limit
                    and n <= w.numel_limit
                ),
                op_hint=w.op_hint,
                note=f"prime-stride perturbation (trigger={p_trig}, control={p_ctrl})",
            )
            if prime_probe.backing_bytes <= max_bytes:
                probes.append(prime_probe)

    return probes


def synth_edge_probes(
    *,
    dtype: str = "float16",
    limit: int = INT32_MAX,
    max_gb: float = 4.5,
) -> list[StridedProbe]:
    """Synthesize the canonical edge-case `as_strided` overflow probe suite.

    Covers:
    * `zero_dim`: empty tensors with huge strides (must NOT expect overflow — FP guard)
    * `one_elem`: single-element tensors with huge strides (must NOT expect overflow — FP guard)
    * `prime_stride`: prime-number strides crossing `limit` (avoids power-of-2 alignment masks)
    * `gt_2gib_strided`: tiny-`numel` (>2 GiB span) views bypassing `numel <= INT32_MAX` guards
    * `negative_stride`: reversed view crossing `limit` in negative stride magnitude
    """
    if dtype not in DTYPE_BYTES:
        raise ValueError(f"unsupported dtype: {dtype}")
    elem_bytes = DTYPE_BYTES[dtype]
    max_bytes = int(max_gb * (1 << 30))

    min_1step = limit // elem_bytes + 1
    min_3step = limit // (3 * elem_bytes) + 1
    p_trig_1 = next_prime(min_1step)
    p_ctrl_1 = prev_prime(max(2, limit // elem_bytes))
    p_trig_3 = next_prime(min_3step)
    p_ctrl_3 = prev_prime(max(2, (limit - 63 * elem_bytes) // (3 * elem_bytes)))

    candidates = [
        # 1. Zero-dim FP guards (numel == 0 => max_reachable_offset == 0)
        _make_probe(
            name=f"zero_dim_2d_{dtype}",
            family="zero_dim",
            dtype=dtype,
            dims=(0, 4),
            strides=(min_1step, 1),
            control_strides=(1, 1),
            offset_limit=limit,
            expects_overflow=False,
            note="empty tensor with huge stride; must never trigger overflow",
        ),
        _make_probe(
            name=f"zero_dim_inner_{dtype}",
            family="zero_dim",
            dtype=dtype,
            dims=(4, 0, 8),
            strides=(min_3step, 8, 1),
            control_strides=(8, 8, 1),
            offset_limit=limit,
            expects_overflow=False,
            note="inner zero dimension; 0 reachable elements",
        ),
        # 2. Single-element FP guards (all dims == 1 => d_i - 1 == 0 => max_reachable_offset == 0)
        _make_probe(
            name=f"one_elem_1d_{dtype}",
            family="one_elem",
            dtype=dtype,
            dims=(1,),
            strides=(p_trig_1,),
            control_strides=(1,),
            offset_limit=limit,
            expects_overflow=False,
            note="1-element view with huge stride; single address 0 only",
        ),
        _make_probe(
            name=f"one_elem_3d_{dtype}",
            family="one_elem",
            dtype=dtype,
            dims=(1, 1, 1),
            strides=(p_trig_1, p_trig_3, 7),
            control_strides=(1, 1, 1),
            offset_limit=limit,
            expects_overflow=False,
            note="3D singleton view; max_offset is strictly 0",
        ),
        # 3. Prime-stride triggers crossing limit without power-of-2 alignment
        _make_probe(
            name=f"prime_stride_2x1_{dtype}",
            family="prime_stride",
            dtype=dtype,
            dims=(2, 1),
            strides=(p_trig_1, 1),
            control_strides=(p_ctrl_1, 1),
            offset_limit=limit,
            expects_overflow=True,
            note=f"2-element prime stride {p_trig_1} crossing {limit} bytes",
        ),
        _make_probe(
            name=f"prime_stride_4x64_{dtype}",
            family="prime_stride",
            dtype=dtype,
            dims=(4, 64),
            strides=(p_trig_3, 1),
            control_strides=(p_ctrl_3, 1),
            offset_limit=limit,
            expects_overflow=True,
            note=f"4x64 tile prime row stride {p_trig_3} crossing {limit} bytes",
        ),
        # 4. >2 GiB strided views with tiny numel (MLX #3836 width-guard bypass)
        _make_probe(
            name=f"gt_2gib_tiny_numel_{dtype}",
            family="gt_2gib_strided",
            dtype=dtype,
            dims=(2, 8),
            strides=(TWO_GIB // elem_bytes + 16, 1),
            offset_limit=limit,
            expects_overflow=True,
            note="numel=16 <= INT32_MAX yet max_offset > 2 GiB",
        ),
        _make_probe(
            name=f"gt_2gib_3d_batch_{dtype}",
            family="gt_2gib_strided",
            dtype=dtype,
            dims=(2, 4, 8),
            strides=(TWO_GIB // elem_bytes + 32, 8, 1),
            offset_limit=limit,
            expects_overflow=True,
            note="3D strided batch view: numel=64, batch stride > 2 GiB",
        ),
        # 5. Negative-stride view crossing limit in offset magnitude
        _make_probe(
            name=f"neg_stride_2x8_{dtype}",
            family="negative_stride",
            dtype=dtype,
            dims=(2, 8),
            strides=(-(min_1step + 1), 1),
            offset_limit=limit,
            expects_overflow=True,
            note="reversed row stride crossing INT32_MAX in magnitude",
        ),
    ]
    return [p for p in candidates if p.backing_bytes <= max_bytes]


def validate_probe(probe: StridedProbe) -> bool:
    """Self-consistency check for a `StridedProbe`."""
    if len(probe.dims) != len(probe.strides) or len(probe.dims) != len(probe.control_strides):
        return False
    if probe.elem_bytes <= 0:
        return False
    if numel(probe.dims) != probe.numel_val:
        return False
    if max_reachable_offset(probe.dims, probe.strides, probe.elem_bytes) != probe.max_offset_bytes:
        return False
    if max_reachable_offset(probe.dims, probe.control_strides, probe.elem_bytes) != probe.control_max_offset_bytes:
        return False
    if probe.expects_overflow:
        if probe.numel_val == 0 or probe.max_offset_bytes <= probe.offset_limit:
            return False
        if probe.control_max_offset_bytes > probe.offset_limit:
            return False
    else:
        if probe.max_offset_bytes > probe.offset_limit:
            return False
    return True


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Synthesize as_strided overflow probes.")
    ap.add_argument("--dtype", default="float16", choices=sorted(DTYPE_BYTES))
    ap.add_argument("--limit", choices=("int32", "uint32"), default="int32")
    ap.add_argument("--max-gb", type=float, default=4.5)
    ap.add_argument("--witness-json", type=str, default="", help="Optional JSON witness file.")
    args = ap.parse_args(argv)

    limit = UINT32_MAX if args.limit == "uint32" else INT32_MAX
    probes: list[StridedProbe] = []
    if args.witness_json:
        with open(args.witness_json, encoding="utf-8") as fh:
            data = json.load(fh)
        items = data if isinstance(data, list) else [data]
        for item in items:
            probes.extend(synth_from_wrap_witness(item, dtype=args.dtype, max_gb=args.max_gb))
    else:
        probes.extend(synth_edge_probes(dtype=args.dtype, limit=limit, max_gb=args.max_gb))

    for p in probes:
        sys.stdout.write(json.dumps(p.to_dict()) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
