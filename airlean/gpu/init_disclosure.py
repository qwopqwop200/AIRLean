"""Two-fill bitwise-complement (`P1` vs `~P1`) differential oracle for uninitialized disclosure.

Implements live A/B/A/B bitwise-complement poison replay (`P1`, `~P1`, `P1`, `~P1`) for detecting
uninitialized `MTLBuffer`, `MTLTexture`, and scratchpad memory disclosure (`InitDisclosure`):

  1. Fill the target uninitialized resource with pattern `P1` and its exact bitwise complement
     `~P1` (every bit in every byte inverted: `P1[i] ^ (~P1)[i] == 0xFF`) across four runs
     `(run_p1_a, run_c1_a, run_p1_b, run_c1_b)`.
  2. Apply the strict determinism gate: any nondeterministic divergence (`run_p1_a != run_p1_b` or
     `run_c1_a != run_c1_b`) immediately aborts with `status="nondeterministic"` and emits ZERO
     disclosure findings.
  3. Partition deterministic differences (`run_p1_a != run_c1_a`) into:
       - `verbatim_spans`: bytes that leaked `P1` verbatim under `P1` and `~P1` verbatim under `~P1`
         (unoverwritten / directly copied uninitialized memory);
       - `transformed_spans`: bytes whose outputs deterministically changed between `P1` and `~P1`
         after computation (e.g. arithmetic or indexing using uninitialized memory).
  4. Zero-FP rule: `to_suspect_findings` ONLY emits `SUSPECT` findings (`kind="init-disclosure"`).
"""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

import numpy as np

from airlean.dispatch import SUSPECT, Finding
from airlean.gpu.uninit_diff import make_poison_buffer

# Non-uniform 4-byte pattern whose bitwise complement flips every bit of every byte.
DEFAULT_P1_BYTES: bytes = b"\xa5\x5a\x3c\xc3"
DEFAULT_TEXTURE_P1_BYTES: bytes = b"\xa5\x3c\x96\x69"


def complement_pattern(p1: bytes | bytearray | memoryview) -> bytes:
    """Return the exact bitwise complement `~P1` (`b ^ 0xFF` for each byte)."""
    raw = bytes(p1)
    if not raw:
        raise ValueError("p1 pattern must be non-empty")
    return bytes(b ^ 0xFF for b in raw)


def _mask_to_spans(mask: np.ndarray) -> list[tuple[int, int]]:
    if mask.size == 0 or not bool(mask.any()):
        return []
    padded = np.empty(mask.size + 2, dtype=np.int8)
    padded[0] = 0
    padded[1:-1] = mask.view(np.uint8)
    padded[-1] = 0
    diff = np.diff(padded)
    starts = np.flatnonzero(diff == 1)
    ends = np.flatnonzero(diff == -1)
    return [(int(s), int(e)) for s, e in zip(starts, ends)]


def _expand_elem_mask(byte_mask: np.ndarray, elem_bytes: int) -> np.ndarray:
    if elem_bytes <= 1 or byte_mask.size == 0:
        return byte_mask
    n = byte_mask.size
    out = np.zeros(n, dtype=np.bool_)
    full = (n // elem_bytes) * elem_bytes
    if full > 0:
        elem_any = byte_mask[:full].reshape(-1, elem_bytes).any(axis=1)
        out[:full] = np.repeat(elem_any, elem_bytes)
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
    """Result of a two-fill bitwise-complement (`P1` vs `~P1`) A/B/A/B disclosure check."""

    resource_kind: str  # buffer | texture | scratchpad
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
    """Analyze A/B/A/B outputs from bitwise-complement fills (`P1`, `~P1`, `P1`, `~P1`).

    When `observe_same_resource=False` (e.g. poisoning a scratchpad and inspecting a separate output
    buffer), all deterministic differences are classified as `transformed_spans`.
    """
    if isinstance(elem_bytes, bool) or not isinstance(elem_bytes, int) or elem_bytes < 1:
        raise ValueError(f"elem_bytes must be a positive integer, got {elem_bytes!r}")

    p1_a = bytes(run_p1_a)
    c1_a = bytes(run_c1_a)
    p1_b = bytes(run_p1_b)
    c1_b = bytes(run_c1_b)
    n = len(p1_a)
    if len(c1_a) != n or len(p1_b) != n or len(c1_b) != n:
        raise ValueError(
            f"all four A/B/A/B complement outputs must have identical length "
            f"(got {len(p1_a)}, {len(c1_a)}, {len(p1_b)}, {len(c1_b)})"
        )

    pat_p1 = bytes(p1_pattern)
    pat_c1 = complement_pattern(pat_p1)

    if n == 0:
        return InitDisclosureReport(
            resource_kind=resource_kind,
            nbytes=0,
            deterministic=True,
            nondeterministic=False,
            disclosed=False,
            status="clean",
            verbatim_spans=[],
            transformed_spans=[],
            nondeterministic_spans=[],
            bit_flip_fraction=0.0,
            p1_pattern=pat_p1,
            c1_pattern=pat_c1,
        )

    op1_a = np.frombuffer(p1_a, dtype=np.uint8)
    oc1_a = np.frombuffer(c1_a, dtype=np.uint8)
    op1_b = np.frombuffer(p1_b, dtype=np.uint8)
    oc1_b = np.frombuffer(c1_b, dtype=np.uint8)

    # 1. Strict A/B/A/B determinism gate
    if p1_a != p1_b or c1_a != c1_b:
        nd_mask = _expand_elem_mask((op1_a != op1_b) | (oc1_a != oc1_b), elem_bytes)
        return InitDisclosureReport(
            resource_kind=resource_kind,
            nbytes=n,
            deterministic=False,
            nondeterministic=True,
            disclosed=False,
            status="nondeterministic",
            verbatim_spans=[],
            transformed_spans=[],
            nondeterministic_spans=_mask_to_spans(nd_mask),
            bit_flip_fraction=0.0,
            p1_pattern=pat_p1,
            c1_pattern=pat_c1,
        )

    # 2. Clean gate: identical outputs under P1 and ~P1
    if p1_a == c1_a:
        return InitDisclosureReport(
            resource_kind=resource_kind,
            nbytes=n,
            deterministic=True,
            nondeterministic=False,
            disclosed=False,
            status="clean",
            verbatim_spans=[],
            transformed_spans=[],
            nondeterministic_spans=[],
            bit_flip_fraction=0.0,
            p1_pattern=pat_p1,
            c1_pattern=pat_c1,
        )

    # 3. Deterministic P1 vs ~P1 divergence
    diff = op1_a != oc1_a
    xor_ff = (op1_a ^ oc1_a) == 0xFF
    diff_count = int(diff.sum())
    bit_flip_fraction = float((diff & xor_ff).sum() / diff_count) if diff_count else 0.0

    if observe_same_resource:
        fill_p1 = np.frombuffer(make_poison_buffer(n, pat_p1), dtype=np.uint8)
        fill_c1 = np.frombuffer(make_poison_buffer(n, pat_c1), dtype=np.uint8)
        verbatim_mask = diff & (op1_a == fill_p1) & (oc1_a == fill_c1)
        transformed_mask = diff & ~verbatim_mask
    else:
        verbatim_mask = np.zeros(n, dtype=np.bool_)
        transformed_mask = diff

    verbatim_mask = _expand_elem_mask(verbatim_mask, elem_bytes)
    transformed_mask = _expand_elem_mask(transformed_mask, elem_bytes) & ~verbatim_mask

    verbatim_spans = _mask_to_spans(verbatim_mask)
    transformed_spans = _mask_to_spans(transformed_mask)

    if verbatim_spans and transformed_spans:
        status = "verbatim_and_transformed"
    elif verbatim_spans:
        status = "verbatim_disclosure"
    elif transformed_spans:
        status = "transformed_disclosure"
    else:
        status = "clean"

    return InitDisclosureReport(
        resource_kind=resource_kind,
        nbytes=n,
        deterministic=True,
        nondeterministic=False,
        disclosed=bool(verbatim_spans or transformed_spans),
        status=status,
        verbatim_spans=verbatim_spans,
        transformed_spans=transformed_spans,
        nondeterministic_spans=[],
        bit_flip_fraction=bit_flip_fraction,
        p1_pattern=pat_p1,
        c1_pattern=pat_c1,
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
    """Execute live A/B/A/B bitwise-complement replay (`P1`, `~P1`, `P1`, `~P1`)."""
    pat_p1 = bytes(p1_pattern)
    pat_c1 = complement_pattern(pat_p1)
    buf_p1 = make_poison_buffer(nbytes, pat_p1)
    buf_c1 = make_poison_buffer(nbytes, pat_c1)
    out_p1_a = bytes(runner_fn(buf_p1))
    out_c1_a = bytes(runner_fn(buf_c1))
    out_p1_b = bytes(runner_fn(buf_p1))
    out_c1_b = bytes(runner_fn(buf_c1))
    return analyze_complement_abab(
        out_p1_a,
        out_c1_a,
        out_p1_b,
        out_c1_b,
        p1_pattern=pat_p1,
        resource_kind=resource_kind,
        elem_bytes=elem_bytes,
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
    """Run two-fill bitwise-complement disclosure replay on a 2D/3D `MTLTexture` payload."""
    for name, val in (("width", width), ("height", height), ("depth", depth), ("bytes_per_pixel", bytes_per_pixel)):
        if isinstance(val, bool) or not isinstance(val, int) or val <= 0:
            raise ValueError(f"{name} must be a positive integer, got {val!r}")
    nbytes = width * height * depth * bytes_per_pixel
    return run_complement_disclosure_oracle(
        runner_fn,
        nbytes,
        p1_pattern=p1_pattern,
        resource_kind="texture",
        elem_bytes=bytes_per_pixel,
        observe_same_resource=observe_same_resource,
    )


def to_suspect_findings(
    kernel: str,
    resource_index: int,
    report: InitDisclosureReport,
    *,
    dispatch_origin: str = "",
) -> list[Finding]:
    """Convert an `InitDisclosureReport` into strictly `SUSPECT` findings.

    Zero-FP rule: emits nothing on clean or nondeterministic runs, and never emits `DEFINITE`
    directly from Python.
    """
    if not report.deterministic or report.nondeterministic or not report.disclosed:
        return []

    findings: list[Finding] = []
    if report.verbatim_spans:
        spans_s = _fmt_spans(report.verbatim_spans)
        findings.append(
            Finding(
                kind="init-disclosure",
                tier=SUSPECT,
                kernel=kernel,
                dispatch_origin=dispatch_origin,
                address=f"{report.resource_kind}({resource_index}) {spans_s}",
                message=(
                    f"P1/~P1 bitwise-complement disclosure ({report.resource_kind}({resource_index})): "
                    f"{report.verbatim_bytes}/{report.nbytes} byte(s) retained initial poison verbatim at "
                    f"{spans_s} (deterministic across A/B/A/B)"
                ),
                details={
                    "source": "init-disclosure",
                    "subtype": "verbatim",
                    "resource_kind": report.resource_kind,
                    "resource_index": resource_index,
                    "nbytes": report.nbytes,
                    "verbatim_bytes": report.verbatim_bytes,
                    "verbatim_spans": [list(s) for s in report.verbatim_spans],
                    "bit_flip_fraction": report.bit_flip_fraction,
                    "abab_stable": True,
                },
            )
        )

    if report.transformed_spans:
        spans_s = _fmt_spans(report.transformed_spans)
        findings.append(
            Finding(
                kind="init-disclosure",
                tier=SUSPECT,
                kernel=kernel,
                dispatch_origin=dispatch_origin,
                address=f"{report.resource_kind}({resource_index}) {spans_s}",
                message=(
                    f"P1/~P1 bitwise-complement disclosure ({report.resource_kind}({resource_index})): "
                    f"{report.transformed_bytes}/{report.nbytes} byte(s) deterministically depend on "
                    f"uninitialized fill at {spans_s} (bit-flip ratio {report.bit_flip_fraction:.2f})"
                ),
                details={
                    "source": "init-disclosure",
                    "subtype": "transformed",
                    "resource_kind": report.resource_kind,
                    "resource_index": resource_index,
                    "nbytes": report.nbytes,
                    "transformed_bytes": report.transformed_bytes,
                    "transformed_spans": [list(s) for s in report.transformed_spans],
                    "bit_flip_fraction": report.bit_flip_fraction,
                    "abab_stable": True,
                },
            )
        )

    return findings
