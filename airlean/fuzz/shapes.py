"""Directed shape synthesis from compiled AIR constants.

Extracts tile sizes, vector widths, alignment masks, divisor/modulo factors, and comparison
thresholds from compiled AIR (`.ll` text or a recording's kernels), then synthesizes targeted
1D/ND candidate shapes (`c - 1`, `c`, `c + 1`, multi-tile remainders, non-contiguous views).

Synthesized shapes only propose program inputs; they never emit findings directly. Findings
come strictly from real recorded Metal launches analysed by `airlean.analyze.run_pipeline`.
"""
from __future__ import annotations

import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from airlean import analyze
from airlean.engine import pipeline
from airlean.gpu.uninit_diff import view_offset_perturbations as _view_offset_perturbations

from ..dispatch import Dispatch, Finding, load_jsonl
from ..record import record

_SIMD_WIDTH = 32
_DEFAULT_TILES = (1, 3, 7, 16, 32, 64)

_RE_DEFINE = re.compile(r"^define\b[^\n]*@(?:\"([^\"]+)\"|([^\s(]+))\s*\(", re.MULTILINE)
_RE_DIVREM = re.compile(r"\b(?:u|s)(?:div|rem)\b[^\n,]*,\s*(-?\d+)\b")
_RE_AND = re.compile(r"\band\s+i(?:8|16|32|64)\b[^\n,]*,\s*(-?\d+)\b")
_RE_SHIFT = re.compile(r"\b(?:shl|lshr|ashr)\b[^\n,]*,\s*(\d+)\b")
_RE_ICMP = re.compile(r"\bicmp\s+(?:eq|ne|ugt|uge|ult|ule|sgt|sge|slt|sle)\s+i(?:8|16|32|64)\b[^\n,]*,\s*(\d+)\b")
_RE_MUL = re.compile(r"\bmul\b[^\n,]*,\s*(\d+)\b")
_RE_VEC = re.compile(r"<(\d+)\s*x\s*(?:i\d+|half|bfloat|float|double)>")


@dataclass(frozen=True)
class KernelConstants:
    """Structural integer constants mined from a kernel's AIR."""

    divisors: tuple[int, ...] = ()
    masks: tuple[int, ...] = ()
    shifts: tuple[int, ...] = ()
    thresholds: tuple[int, ...] = ()
    multipliers: tuple[int, ...] = ()
    vec_widths: tuple[int, ...] = ()

    def tile_candidates(self) -> tuple[int, ...]:
        """Ordered, deduplicated structural sizes implied by the mined constants."""
        out: list[int] = []
        seen: set[int] = set()

        def _add(v: int) -> None:
            if v >= 2 and v not in seen:
                seen.add(v)
                out.append(v)

        for v in self.thresholds:
            _add(v)
        for v in self.divisors:
            _add(v)
        for m in self.masks:
            # Positive `2^k - 1` mask or negative `-2^k` alignment mask (`and %x, -64`).
            if m > 0 and ((m + 1) & m) == 0:
                _add(m + 1)
            elif m < 0:
                k = -m
                if k >= 2 and (k & (k - 1)) == 0:
                    _add(k)
        for s in self.shifts:
            if 1 <= s <= 16:
                _add(1 << s)
        for v in self.multipliers:
            _add(v)
        for v in self.vec_widths:
            _add(v)
        _add(_SIMD_WIDTH)
        return tuple(out)


@dataclass(frozen=True)
class ShapeProposal:
    """One candidate tensor/launch shape proposed by directed synthesis."""

    shape: tuple[int, ...]
    reason: str
    source_const: int | None = None
    stride_mode: str = "contiguous"


@dataclass
class RecordedProposalResult:
    """Outcome of running one proposed shape through real recording and analysis."""

    proposal: ShapeProposal
    recording: Path
    dispatches: int
    findings: list[Finding] = field(default_factory=list)


def _kernel_body(ll_text: str, kernel: str | None) -> str:
    """Return the AIR text for `kernel`, or the full module if `kernel` is None."""
    if kernel is None:
        return ll_text
    matches = list(_RE_DEFINE.finditer(ll_text))
    for i, m in enumerate(matches):
        name = m.group(1) or m.group(2)
        if name == kernel:
            end = matches[i + 1].start() if i + 1 < len(matches) else len(ll_text)
            return ll_text[m.start():end]
    return ""


def _bounded(values: Sequence[int], lo: int, hi: int) -> tuple[int, ...]:
    return tuple(sorted({v for v in values if lo <= v <= hi}))


def extract_air_constants(
    ll_text: str,
    *,
    kernel: str | None = None,
    max_const: int = 1 << 20,
) -> KernelConstants:
    """Extract tile, alignment, vectorization, divisor, and branch-threshold constants from AIR."""
    body = _kernel_body(ll_text, kernel)
    if not body:
        return KernelConstants()

    divisors = [abs(int(m.group(1))) for m in _RE_DIVREM.finditer(body)]
    masks = [int(m.group(1)) for m in _RE_AND.finditer(body)]
    shifts = [int(m.group(1)) for m in _RE_SHIFT.finditer(body)]
    thresholds = [int(m.group(1)) for m in _RE_ICMP.finditer(body)]
    multipliers = [int(m.group(1)) for m in _RE_MUL.finditer(body)]
    vec_widths = [int(m.group(1)) for m in _RE_VEC.finditer(body)]

    return KernelConstants(
        divisors=_bounded(divisors, 2, max_const),
        masks=tuple(sorted({m for m in masks if (1 <= m <= max_const) or (-max_const <= m <= -2)})),
        shifts=_bounded(shifts, 1, 20),
        thresholds=_bounded(thresholds, 2, max_const),
        multipliers=_bounded(multipliers, 2, max_const),
        vec_widths=_bounded(vec_widths, 2, 64),
    )


def extract_recording_constants(
    rec_path: Path,
    *,
    max_const: int = 1 << 20,
) -> dict[str, KernelConstants]:
    """Extract per-kernel AIR constants from all kernels present in a recording."""
    dispatches = load_jsonl(rec_path)
    out: dict[str, KernelConstants] = {}
    seen: set[tuple[str, str]] = set()
    for d in dispatches:
        ll, _ = pipeline.ll_for_dispatch(d, None)
        if ll is None or not ll.exists():
            continue
        key = (d.kernel, str(ll))
        if key in seen:
            continue
        seen.add(key)
        text = ll.read_text(errors="replace")
        consts = extract_air_constants(text, kernel=d.kernel, max_const=max_const)
        if d.kernel not in out:
            out[d.kernel] = consts
    return out


def synthesize_1d_sizes(
    consts: KernelConstants,
    *,
    max_size: int = 1 << 16,
    limit: int = 64,
) -> list[ShapeProposal]:
    """Synthesize directed 1D sizes around extracted constants (`c - 1`, `c`, `c + 1`, tails)."""
    proposals: list[ShapeProposal] = []
    seen: set[int] = set()

    def _push(n: int, reason: str, src: int | None) -> None:
        if len(proposals) >= limit or n < 1 or n > max_size or n in seen:
            return
        seen.add(n)
        proposals.append(ShapeProposal((n,), reason, source_const=src))

    tiles = consts.tile_candidates()
    for c in tiles:
        _push(c + 1, f"tile+1 ({c})", c)
        _push(c - 1, f"tile-1 ({c})", c)
        _push(c, f"tile ({c})", c)
    for c in tiles:
        _push(2 * c + 1, f"2*tile+1 ({c})", c)
        _push(2 * c - 1, f"2*tile-1 ({c})", c)
    for n in _DEFAULT_TILES:
        _push(n, "baseline edge", None)
    return proposals


def synthesize_shapes(
    consts: KernelConstants,
    *,
    ndim: int = 2,
    max_elems: int = 1 << 18,
    limit: int = 48,
    include_non_contiguous: bool = True,
) -> list[ShapeProposal]:
    """Synthesize directed N-dimensional shapes and optional non-contiguous views."""
    if ndim < 1:
        raise ValueError("ndim must be >= 1")
    if ndim == 1:
        return synthesize_1d_sizes(consts, max_size=max_elems, limit=limit)

    edges = synthesize_1d_sizes(consts, max_size=min(max_elems, 4096), limit=max(limit, 24))
    proposals: list[ShapeProposal] = []
    seen: set[tuple[tuple[int, ...], str]] = set()

    def _fits(shape: tuple[int, ...]) -> bool:
        prod = 1
        for dim in shape:
            if dim < 1:
                return False
            prod *= dim
            if prod > max_elems:
                return False
        return True

    def _push(shape: tuple[int, ...], reason: str, src: int | None, stride_mode: str = "contiguous") -> None:
        key = (shape, stride_mode)
        if len(proposals) >= limit or key in seen or not _fits(shape):
            return
        seen.add(key)
        proposals.append(ShapeProposal(shape, reason, source_const=src, stride_mode=stride_mode))

    tiles = consts.tile_candidates()
    lead = (1,) * (ndim - 2)
    # Emit 2D tile-boundary and non-contiguous shapes first so small budgets always cover them.
    for c in tiles[:6]:
        if c + 1 <= 512:
            _push((*lead, c + 1, c + 1), f"square tile+1 ({c})", c)
            _push((*lead, max(1, c - 1), c + 1), f"rect tile-1 x tile+1 ({c})", c)
            if include_non_contiguous:
                _push((*lead, c + 1, max(1, c - 1)), f"transposed tile ({c})", c, stride_mode="transposed")
                _push((*lead, 3, c + 1), f"strided row-pad ({c})", c, stride_mode="row_padded")
    # Pair tile-adjacent inner dimensions with small outer dimensions to hit tail/remainder paths.
    for ep in edges:
        inner = ep.shape[0]
        _push((*lead, 1, inner), f"1x inner {ep.reason}", ep.source_const)
        if inner <= 512:
            _push((*lead, 3, inner), f"3x inner {ep.reason}", ep.source_const)
    return proposals


def view_offset_perturbations(elem_bytes: int, total_bytes: int) -> list[dict]:
    """Generate `offset_1elem`, `offset_16b`, and `padded_stride` buffer layouts for misaligned
    vector-load, base-offset, and padding-leak testing."""
    return _view_offset_perturbations(elem_bytes, total_bytes)


def run_directed_campaign(
    cmd_for_proposal: Callable[[ShapeProposal], Sequence[str]],
    proposals: Sequence[ShapeProposal],
    out_dir: Path,
    *,
    options: analyze.Options | None = None,
) -> list[RecordedProposalResult]:
    """Record each proposed shape and analyse only the real recorded Metal launches.

    Synthesized shapes never become findings on their own; every returned finding is produced
    by `airlean.analyze.run_pipeline` on the real recorded launches.
    """
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    opts = options or analyze.Options()
    results: list[RecordedProposalResult] = []
    for idx, prop in enumerate(proposals):
        rec_path = out_dir / f"shape_{idx:03d}.jsonl"
        cmd = list(cmd_for_proposal(prop))
        dispatches: list[Dispatch] = record(cmd, rec_path)
        if not dispatches:
            results.append(RecordedProposalResult(prop, rec_path, 0, []))
            continue
        rep = analyze.run_pipeline(dispatches, rec_path, opts)
        results.append(RecordedProposalResult(prop, rec_path, len(dispatches), list(rep.findings)))
    return results
