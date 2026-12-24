"""Two-fill bitwise-complement (P1 vs ~P1) A/B/A/B differential oracle for uninitialized disclosure."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

import numpy as np

from airlean.dispatch import SUSPECT, Finding
from airlean.gpu.uninit_diff import make_poison_buffer

DEFAULT_P1_BYTES: bytes = b"\xa5\x5a\x3c\xc3"
DEFAULT_TEXTURE_P1_BYTES: bytes = b"\xa5\x3c\x96\x69"


def complement_pattern(p1: bytes | bytearray | memoryview) -> bytes:
    raw = bytes(p1)
    if not raw:
        raise ValueError("p1 pattern must be non-empty")
    return bytes(b ^ 0xFF for b in raw)


def _mask_to_spans(mask: np.ndarray) -> list[tuple[int, int]]:
    if mask.size == 0 or not bool(mask.any()):
        return []
    padded = np.zeros(mask.size + 2, dtype=np.int8)
    padded[1:-1] = mask.view(np.uint8)
    diff = np.diff(padded)
    return [(int(s), int(e)) for s, e in zip(np.flatnonzero(diff == 1), np.flatnonzero(diff == -1))]


def _expand_elem_mask(byte_mask: np.ndarray, elem_bytes: int) -> np.ndarray:
    if elem_bytes <= 1 or byte_mask.size == 0:
        return byte_mask
    n = byte_mask.size
    out = np.zeros(n, dtype=np.bool_)
    full = (n // elem_bytes) * elem_bytes
    if full > 0:
        out[:full] = np.repeat(byte_mask[:full].reshape(-1, elem_bytes).any(axis=1), elem_bytes)
    if full < n:
        out[full:] = byte_mask[full:]
    return out


def _fmt_spans(spans: list[tuple[int, int]], limit: int = 8) -> str:
    if not spans:
        return "none"
    parts = [f"[{lo}, {hi})" for lo, hi in spans[:limit]]
    if len(spans) > limit:
        parts.append(f"... (+{len(spans) - limit} more)")
    return ", ".join(parts)


@dataclass(frozen=True)
class InitDisclosureReport:
    resource_kind: str
    nbytes: int
    deterministic: bool
    nondeterministic: bool
    disclosed: bool
    status: str
    verbatim_spans: list[tuple[int, int]]
    transformed_spans: list[tuple[int, int]]
    nondeterministic_spans: list[tuple[int, int]] = field(default_factory=list)
    bit_flip_fraction: float = 0.0
    p1_pattern: bytes = DEFAULT_P1_BYTES
    c1_pattern: bytes = field(default_factory=lambda: complement_pattern(DEFAULT_P1_BYTES))

    @property
    def verbatim_bytes(self) -> int:
        return sum(hi - lo for lo, hi in self.verbatim_spans)

    @property
    def transformed_bytes(self) -> int:
        return sum(hi - lo for lo, hi in self.transformed_spans)

    @property
    def is_clean(self) -> bool:
        return self.status == "clean"


def analyze_complement_abab(
    run_p1_a: bytes | bytearray | memoryview,
    run_c1_a: bytes | bytearray | memoryview,
    run_p1_b: bytes | bytearray | memoryview,
    run_c1_b: bytes | bytearray | memoryview,
    *,
    p1_pattern: bytes | bytearray | memoryview = DEFAULT_P1_BYTES,
    resource_kind: str = "buffer",
    elem_bytes: int = 1,
    observe_same_resource: bool = True,
) -> InitDisclosureReport:
    if isinstance(elem_bytes, bool) or not isinstance(elem_bytes, int) or elem_bytes < 1:
        raise ValueError(f"elem_bytes must be a positive integer, got {elem_bytes!r}")
    p1_a, c1_a, p1_b, c1_b = bytes(run_p1_a), bytes(run_c1_a), bytes(run_p1_b), bytes(run_c1_b)
    n = len(p1_a)
    if len(c1_a) != n or len(p1_b) != n or len(c1_b) != n:
        raise ValueError(f"A/B/A/B outputs length mismatch: {len(p1_a)}, {len(c1_a)}, {len(p1_b)}, {len(c1_b)}")
    pat_p1, pat_c1 = bytes(p1_pattern), complement_pattern(p1_pattern)
    if n == 0 or (p1_a == p1_b and c1_a == c1_b and p1_a == c1_a):
        return InitDisclosureReport(resource_kind, n, True, False, False, "clean", [], [], [], 0.0, pat_p1, pat_c1)

    op1_a, oc1_a = np.frombuffer(p1_a, dtype=np.uint8), np.frombuffer(c1_a, dtype=np.uint8)
    op1_b, oc1_b = np.frombuffer(p1_b, dtype=np.uint8), np.frombuffer(c1_b, dtype=np.uint8)
    if p1_a != p1_b or c1_a != c1_b:
        nd = _mask_to_spans(_expand_elem_mask((op1_a != op1_b) | (oc1_a != oc1_b), elem_bytes))
        return InitDisclosureReport(resource_kind, n, False, True, False, "nondeterministic", [], [], nd, 0.0, pat_p1, pat_c1)

    diff = op1_a != oc1_a
    dc = int(diff.sum())
    bff = float((diff & ((op1_a ^ oc1_a) == 0xFF)).sum() / dc) if dc else 0.0
    if observe_same_resource:
        fp1 = np.frombuffer(make_poison_buffer(n, pat_p1), dtype=np.uint8)
        fc1 = np.frombuffer(make_poison_buffer(n, pat_c1), dtype=np.uint8)
        vmask = diff & (op1_a == fp1) & (oc1_a == fc1)
        tmask = diff & ~vmask
    else:
        vmask, tmask = np.zeros(n, dtype=np.bool_), diff
    vmask = _expand_elem_mask(vmask, elem_bytes)
    tmask = _expand_elem_mask(tmask, elem_bytes) & ~vmask
    vspans, tspans = _mask_to_spans(vmask), _mask_to_spans(tmask)
    status = (
        "verbatim_and_transformed" if (vspans and tspans)
        else "verbatim_disclosure" if vspans
        else "transformed_disclosure" if tspans
        else "clean"
    )
    return InitDisclosureReport(
        resource_kind, n, True, False, bool(vspans or tspans), status, vspans, tspans, [], bff, pat_p1, pat_c1
    )


def run_complement_disclosure_oracle(
    runner_fn: Callable[[bytes], bytes],
    nbytes: int,
    *,
    p1_pattern: bytes = DEFAULT_P1_BYTES,
    resource_kind: str = "buffer",
    elem_bytes: int = 1,
    observe_same_resource: bool = True,
) -> InitDisclosureReport:
    pat_p1, pat_c1 = bytes(p1_pattern), complement_pattern(p1_pattern)
    bp1, bc1 = make_poison_buffer(nbytes, pat_p1), make_poison_buffer(nbytes, pat_c1)
    return analyze_complement_abab(
        bytes(runner_fn(bp1)), bytes(runner_fn(bc1)), bytes(runner_fn(bp1)), bytes(runner_fn(bc1)),
        p1_pattern=pat_p1, resource_kind=resource_kind, elem_bytes=elem_bytes,
        observe_same_resource=observe_same_resource,
    )


def run_texture_complement_oracle(
    runner_fn: Callable[[bytes], bytes],
    width: int,
    height: int,
    bytes_per_pixel: int,
    *,
    depth: int = 1,
    p1_pattern: bytes = DEFAULT_TEXTURE_P1_BYTES,
    observe_same_resource: bool = True,
) -> InitDisclosureReport:
    for name, val in (("width", width), ("height", height), ("depth", depth), ("bytes_per_pixel", bytes_per_pixel)):
        if isinstance(val, bool) or not isinstance(val, int) or val <= 0:
            raise ValueError(f"{name} must be a positive integer, got {val!r}")
    return run_complement_disclosure_oracle(
        runner_fn, width * height * depth * bytes_per_pixel, p1_pattern=p1_pattern,
        resource_kind="texture", elem_bytes=bytes_per_pixel, observe_same_resource=observe_same_resource,
    )


def to_suspect_findings(
    kernel: str, resource_index: int, report: InitDisclosureReport, *, dispatch_origin: str = ""
) -> list[Finding]:
    """Emit strictly SUSPECT findings (zero-FP: clean/nondeterministic -> [])."""
    if not report.deterministic or report.nondeterministic or not report.disclosed:
        return []
    findings: list[Finding] = []
    for subtype, spans, n_leaked, key_prefix in (
        ("verbatim", report.verbatim_spans, report.verbatim_bytes, "verbatim"),
        ("transformed", report.transformed_spans, report.transformed_bytes, "transformed"),
    ):
        if not spans:
            continue
        spans_s = _fmt_spans(spans)
        findings.append(
            Finding(
                kind="init-disclosure",
                tier=SUSPECT,
                kernel=kernel,
                dispatch_origin=dispatch_origin,
                address=f"{report.resource_kind}({resource_index}) {spans_s}",
                message=(
                    f"P1/~P1 bitwise-complement disclosure ({report.resource_kind}({resource_index})): "
                    f"{n_leaked}/{report.nbytes} byte(s) ({subtype}) at {spans_s}"
                ),
                details={
                    "source": "init-disclosure",
                    "subtype": subtype,
                    "resource_kind": report.resource_kind,
                    "resource_index": resource_index,
                    "nbytes": report.nbytes,
                    f"{key_prefix}_bytes": n_leaked,
                    f"{key_prefix}_spans": [list(s) for s in spans],
                    "bit_flip_fraction": report.bit_flip_fraction,
                    "abab_stable": True,
                },
            )
        )
    return findings
