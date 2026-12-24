"""A/B/A/B uninitialized output-buffer and scratchpad differential analysis.

Pure Python + NumPy differential oracle for single-dispatch output completeness and
uninitialized-memory sensitivity (modeled on dual-poison A/B/A/B schedules):

  1. Fill a writable output buffer (or scratchpad) with two distinct poison patterns A and B
     in an A / B / A / B schedule (`run_a1, run_b1, run_a2, run_b2`).
  2. Separate nondeterminism (`run_a1 != run_a2` or `run_b1 != run_b2`) from deterministic
     poison sensitivity (`run_a1 == run_a2` and `run_b1 == run_b2` and `run_a1 != run_b1`).
  3. Partition deterministic differences into:
       - `unwritten_spans`: bytes/elements that retained poison A in run A and poison B in run B
         verbatim (never overwritten by the kernel);
       - `uninit_dependent_spans`: bytes/elements whose outputs differ deterministically between
         run A and run B after mutating the initial poison value (computed from uninitialized
         storage, e.g. `out[i] += 1.0f` or reading an uninitialized scratchpad).
  4. Zero-FP rule: `to_suspect_findings` ONLY emits `SUSPECT` findings (`kind="unwritten-output"`
     or `kind="uninit-read"`). Lean remains the sole decider of higher tiers.
"""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field

import numpy as np

from airlean.dispatch import SUSPECT, Finding

# Dual float32 poison patterns: +1.0f vs -1.0f (finite, exact, opposite sign).
POISON_A_F32: int = 0x3F800000
POISON_A_BYTES: bytes = b"\x00\x00\x80\x3f"
POISON_B_F32: int = 0xBF800000
POISON_B_BYTES: bytes = b"\x00\x00\x80\xbf"

# Non-float bit-complement poison patterns (every byte differs: 0xA5 vs 0x5A).
POISON_A_NONFLOAT: int = 0xA5A5A5A5
POISON_A_NONFLOAT_BYTES: bytes = b"\xa5\xa5\xa5\xa5"
POISON_B_NONFLOAT: int = 0x5A5A5A5A
POISON_B_NONFLOAT_BYTES: bytes = b"\x5a\x5a\x5a\x5a"

# Zero-vs-qNaN patterns for scratchpad / workspace uninitialized-read probing.
SCRATCH_ZERO_U32: int = 0x00000000
SCRATCH_ZERO_BYTES: bytes = b"\x00\x00\x00\x00"
SCRATCH_QNAN_U32: int = 0x7FC00000
SCRATCH_QNAN_BYTES: bytes = b"\x00\x00\xc0\x7f"

POISON_MODES: dict[str, tuple[bytes, bytes]] = {
    "f32": (POISON_A_BYTES, POISON_B_BYTES),
    "nonfloat": (POISON_A_NONFLOAT_BYTES, POISON_B_NONFLOAT_BYTES),
    "bytes": (POISON_A_NONFLOAT_BYTES, POISON_B_NONFLOAT_BYTES),
    "zero_vs_nan": (SCRATCH_ZERO_BYTES, SCRATCH_QNAN_BYTES),
    "scratchpad": (SCRATCH_ZERO_BYTES, SCRATCH_QNAN_BYTES),
}


def poison_pair(mode: str = "f32") -> tuple[bytes, bytes]:
    """Return `(poison_a, poison_b)` byte patterns for the named poison mode."""
    key = mode.strip().lower()
    if key not in POISON_MODES:
        valid = ", ".join(sorted(POISON_MODES))
        raise ValueError(f"unknown poison mode {mode!r} (valid: {valid})")
    return POISON_MODES[key]


def make_poison_buffer(nbytes: int, pattern: bytes) -> bytes:
    """Create an `nbytes`-byte buffer filled by repeating `pattern`."""
    if isinstance(nbytes, bool) or not isinstance(nbytes, int) or nbytes < 0:
        raise ValueError(f"nbytes must be a non-negative integer, got {nbytes!r}")
    pat = bytes(pattern)
    if nbytes == 0:
        return b""
    if not pat:
        raise ValueError("pattern must be non-empty")
    reps = (nbytes + len(pat) - 1) // len(pat)
    return (pat * reps)[:nbytes]


def _mask_to_spans(mask: np.ndarray) -> list[tuple[int, int]]:
    """Convert a 1D boolean mask into maximal half-open `[start, end)` byte spans."""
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


def _fmt_spans(spans: list[tuple[int, int]], limit: int = 8) -> str:
    if not spans:
        return "none"
    parts = [f"[{lo}, {hi})" for lo, hi in spans[:limit]]
    if len(spans) > limit:
        parts.append(f"... (+{len(spans) - limit} more)")
    return ", ".join(parts)


def _expand_poison(nbytes: int, poison: bytes, label: str) -> bytes:
    raw = bytes(poison)
    if len(raw) == nbytes:
        return raw
    if nbytes == 0:
        return b""
    if not raw:
        raise ValueError(f"{label} must be non-empty")
    if len(raw) > nbytes:
        raise ValueError(f"{label} length ({len(raw)}) exceeds output length ({nbytes})")
    return make_poison_buffer(nbytes, raw)


def _is_periodic(arr: np.ndarray, period: int) -> bool:
    n = arr.size
    if period <= 0 or period > n:
        return False
    tile = arr[:period]
    full = (n // period) * period
    if full > 0:
        if not bool((arr[:full].reshape(-1, period) == tile).all()):
            return False
    rem = n - full
    if rem > 0 and not bool((arr[full:] == tile[:rem]).all()):
        return False
    return True


def _infer_unit_bytes(
    raw_pa: bytes,
    raw_pb: bytes,
    pa_arr: np.ndarray,
    pb_arr: np.ndarray,
    elem_bytes: int | None,
) -> int:
    if elem_bytes is not None:
        if isinstance(elem_bytes, bool) or not isinstance(elem_bytes, int) or elem_bytes < 1:
            raise ValueError(f"elem_bytes must be a positive integer, got {elem_bytes!r}")
        return elem_bytes
    n = pa_arr.size
    if n == 0:
        return 1
    if bool((pa_arr != pb_arr).all()):
        return 1
    if 0 < len(raw_pa) == len(raw_pb) < n and len(raw_pa) <= 16:
        return len(raw_pa)
    for period in (2, 4, 8, 16):
        if n >= period and _is_periodic(pa_arr, period) and _is_periodic(pb_arr, period):
            if bool((pa_arr[:period] != pb_arr[:period]).any()):
                return period
    return 1


def _expand_elem_mask(byte_mask: np.ndarray, unit: int) -> np.ndarray:
    """Promote a byte difference mask to `unit`-byte element granularity when `unit > 1`."""
    if unit <= 1 or byte_mask.size == 0:
        return byte_mask
    n = byte_mask.size
    out = np.zeros(n, dtype=np.bool_)
    full = (n // unit) * unit
    if full > 0:
        elem_any = byte_mask[:full].reshape(-1, unit).any(axis=1)
        out[:full] = np.repeat(elem_any, unit)
    if full < n:
        out[full:] = byte_mask[full:]
    return out


@dataclass(frozen=True)
class UninitDiffReport:
    """Result of an A/B/A/B uninitialized output-buffer or scratchpad differential run."""

    nbytes: int
    deterministic: bool
    nondeterministic: bool
    outputs_differ: bool
    status: str
    unwritten_spans: list[tuple[int, int]]
    uninit_dependent_spans: list[tuple[int, int]]
    nondeterministic_spans: list[tuple[int, int]] = field(default_factory=list)
    mode: str = "f32"
    nan_propagated: bool = False

    @property
    def unwritten_bytes(self) -> int:
        return sum(hi - lo for lo, hi in self.unwritten_spans)

    @property
    def uninit_dependent_bytes(self) -> int:
        return sum(hi - lo for lo, hi in self.uninit_dependent_spans)

    @property
    def is_clean(self) -> bool:
        return self.status == "clean"


def analyze_ab_ab_outputs(
    run_a1: bytes | bytearray | memoryview,
    run_b1: bytes | bytearray | memoryview,
    run_a2: bytes | bytearray | memoryview,
    run_b2: bytes | bytearray | memoryview,
    *,
    poison_a: bytes | bytearray | memoryview,
    poison_b: bytes | bytearray | memoryview,
    elem_bytes: int | None = None,
    mode: str = "f32",
) -> UninitDiffReport:
    """Classify A/B/A/B outputs into clean, nondeterministic, unwritten, or uninit-dependent.

    `poison_a` and `poison_b` may be either full-length buffers matching the outputs or short
    repeating byte patterns (such as `POISON_A_BYTES` / `POISON_B_BYTES`).
    """
    a1 = bytes(run_a1)
    b1 = bytes(run_b1)
    a2 = bytes(run_a2)
    b2 = bytes(run_b2)
    n = len(a1)
    if len(b1) != n or len(a2) != n or len(b2) != n:
        raise ValueError(
            f"all four A/B/A/B outputs must have identical length "
            f"(got {len(a1)}, {len(b1)}, {len(a2)}, {len(b2)})"
        )

    raw_pa = bytes(poison_a)
    raw_pb = bytes(poison_b)
    pa_bytes = _expand_poison(n, raw_pa, "poison_a")
    pb_bytes = _expand_poison(n, raw_pb, "poison_b")

    if n == 0:
        return UninitDiffReport(
            nbytes=0,
            deterministic=True,
            nondeterministic=False,
            outputs_differ=False,
            status="clean",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=[],
            mode=mode,
        )

    oa1 = np.frombuffer(a1, dtype=np.uint8)
    ob1 = np.frombuffer(b1, dtype=np.uint8)
    oa2 = np.frombuffer(a2, dtype=np.uint8)
    ob2 = np.frombuffer(b2, dtype=np.uint8)
    pa = np.frombuffer(pa_bytes, dtype=np.uint8)
    pb = np.frombuffer(pb_bytes, dtype=np.uint8)
    unit = _infer_unit_bytes(raw_pa, raw_pb, pa, pb, elem_bytes)

    # 1. Determinism gate: nondeterminism must NEVER be misclassified as uninit sensitivity.
    if a1 != a2 or b1 != b2:
        nd_mask = _expand_elem_mask((oa1 != oa2) | (ob1 != ob2), unit)
        return UninitDiffReport(
            nbytes=n,
            deterministic=False,
            nondeterministic=True,
            outputs_differ=(a1 != b1),
            status="nondeterministic",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=_mask_to_spans(nd_mask),
            mode=mode,
        )

    # 2. Clean gate: identical outputs under poison A and poison B.
    if a1 == b1:
        return UninitDiffReport(
            nbytes=n,
            deterministic=True,
            nondeterministic=False,
            outputs_differ=False,
            status="clean",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=[],
            mode=mode,
        )

    # 3. Deterministic A/B divergence: partition into unwritten vs computed-from-uninit spans.
    unwritten_mask = np.zeros(n, dtype=np.bool_)
    uninit_dep_mask = np.zeros(n, dtype=np.bool_)

    if unit == 1:
        diff = oa1 != ob1
        unwritten_mask = diff & (oa1 == pa) & (ob1 == pb)
        uninit_dep_mask = diff & ~unwritten_mask
    else:
        full = (n // unit) * unit
        if full > 0:
            oa_u = oa1[:full].reshape(-1, unit)
            ob_u = ob1[:full].reshape(-1, unit)
            pa_u = pa[:full].reshape(-1, unit)
            pb_u = pb[:full].reshape(-1, unit)
            elem_diff = (oa_u != ob_u).any(axis=1)
            elem_unwritten = elem_diff & (oa_u == pa_u).all(axis=1) & (ob_u == pb_u).all(axis=1)
            elem_uninit_dep = elem_diff & ~elem_unwritten
            unwritten_mask[:full] = np.repeat(elem_unwritten, unit)
            uninit_dep_mask[:full] = np.repeat(elem_uninit_dep, unit)
        if full < n:
            tail_diff = oa1[full:] != ob1[full:]
            tail_unwritten = tail_diff & (oa1[full:] == pa[full:]) & (ob1[full:] == pb[full:])
            unwritten_mask[full:] = tail_unwritten
            uninit_dep_mask[full:] = tail_diff & ~tail_unwritten

    unwritten_spans = _mask_to_spans(unwritten_mask)
    uninit_dep_spans = _mask_to_spans(uninit_dep_mask)

    if unwritten_spans and uninit_dep_spans:
        status = "unwritten_and_uninit_dependent"
    elif unwritten_spans:
        status = "unwritten"
    elif uninit_dep_spans:
        status = "uninit_dependent"
    else:
        status = "clean"

    return UninitDiffReport(
        nbytes=n,
        deterministic=True,
        nondeterministic=False,
        outputs_differ=True,
        status=status,
        unwritten_spans=unwritten_spans,
        uninit_dependent_spans=uninit_dep_spans,
        nondeterministic_spans=[],
        mode=mode,
    )


def analyze_scratchpad_zero_vs_nan(
    run_zero1: bytes | bytearray | memoryview,
    run_nan1: bytes | bytearray | memoryview,
    run_zero2: bytes | bytearray | memoryview,
    run_nan2: bytes | bytearray | memoryview,
    *,
    elem_bytes: int = 4,
) -> UninitDiffReport:
    """Analyze outputs observed while poisoning a scratchpad buffer with zero vs qNaN.

    Because the observed buffer is typically a separate kernel output (not the scratchpad
    itself), deterministic differences are classified as `uninit_dependent_spans` (reads of
    uninitialized scratchpad state), and `nan_propagated` records whether IEEE float32 NaN
    appeared in the qNaN-poisoned run where the zero-poisoned run was finite.
    """
    z1 = bytes(run_zero1)
    n1 = bytes(run_nan1)
    z2 = bytes(run_zero2)
    n2 = bytes(run_nan2)
    n = len(z1)
    if len(n1) != n or len(z2) != n or len(n2) != n:
        raise ValueError(
            f"all four scratchpad A/B/A/B outputs must have identical length "
            f"(got {len(z1)}, {len(n1)}, {len(z2)}, {len(n2)})"
        )
    if isinstance(elem_bytes, bool) or not isinstance(elem_bytes, int) or elem_bytes < 1:
        raise ValueError(f"elem_bytes must be a positive integer, got {elem_bytes!r}")

    if n == 0:
        return UninitDiffReport(
            nbytes=0,
            deterministic=True,
            nondeterministic=False,
            outputs_differ=False,
            status="clean",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=[],
            mode="zero_vs_nan",
            nan_propagated=False,
        )

    oz1 = np.frombuffer(z1, dtype=np.uint8)
    on1 = np.frombuffer(n1, dtype=np.uint8)
    oz2 = np.frombuffer(z2, dtype=np.uint8)
    on2 = np.frombuffer(n2, dtype=np.uint8)

    if z1 != z2 or n1 != n2:
        nd_mask = _expand_elem_mask((oz1 != oz2) | (on1 != on2), elem_bytes)
        return UninitDiffReport(
            nbytes=n,
            deterministic=False,
            nondeterministic=True,
            outputs_differ=(z1 != n1),
            status="nondeterministic",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=_mask_to_spans(nd_mask),
            mode="zero_vs_nan",
            nan_propagated=False,
        )

    if z1 == n1:
        return UninitDiffReport(
            nbytes=n,
            deterministic=True,
            nondeterministic=False,
            outputs_differ=False,
            status="clean",
            unwritten_spans=[],
            uninit_dependent_spans=[],
            nondeterministic_spans=[],
            mode="zero_vs_nan",
            nan_propagated=False,
        )

    dep_mask = np.zeros(n, dtype=np.bool_)
    if elem_bytes == 1:
        dep_mask = oz1 != on1
    else:
        full = (n // elem_bytes) * elem_bytes
        if full > 0:
            elem_diff = (oz1[:full].reshape(-1, elem_bytes) != on1[:full].reshape(-1, elem_bytes)).any(axis=1)
            dep_mask[:full] = np.repeat(elem_diff, elem_bytes)
        if full < n:
            dep_mask[full:] = oz1[full:] != on1[full:]

    nan_propagated = False
    if n >= 4 and n % 4 == 0:
        zf = np.frombuffer(z1, dtype="<f4")
        nf = np.frombuffer(n1, dtype="<f4")
        nan_propagated = bool((np.isnan(nf) & ~np.isnan(zf)).any())

    return UninitDiffReport(
        nbytes=n,
        deterministic=True,
        nondeterministic=False,
        outputs_differ=True,
        status="uninit_dependent",
        unwritten_spans=[],
        uninit_dependent_spans=_mask_to_spans(dep_mask),
        nondeterministic_spans=[],
        mode="zero_vs_nan",
        nan_propagated=nan_propagated,
    )


def run_ab_ab_differential(
    runner_fn: Callable[[bytes], bytes],
    nbytes: int,
    *,
    poison_a: bytes = POISON_A_BYTES,
    poison_b: bytes = POISON_B_BYTES,
    elem_bytes: int | None = None,
    mode: str = "f32",
) -> UninitDiffReport:
    """Execute `runner_fn` in an A/B/A/B poison schedule and analyze the resulting outputs."""
    buf_a = make_poison_buffer(nbytes, poison_a)
    buf_b = make_poison_buffer(nbytes, poison_b)
    run_a1 = bytes(runner_fn(buf_a))
    run_b1 = bytes(runner_fn(buf_b))
    run_a2 = bytes(runner_fn(buf_a))
    run_b2 = bytes(runner_fn(buf_b))
    inferred_unit = elem_bytes
    if inferred_unit is None and len(poison_a) == len(poison_b) and 1 <= len(poison_a) <= 16:
        pa_pat = np.frombuffer(poison_a, dtype=np.uint8)
        pb_pat = np.frombuffer(poison_b, dtype=np.uint8)
        inferred_unit = 1 if bool((pa_pat != pb_pat).all()) else len(poison_a)
    return analyze_ab_ab_outputs(
        run_a1,
        run_b1,
        run_a2,
        run_b2,
        poison_a=buf_a,
        poison_b=buf_b,
        elem_bytes=inferred_unit,
        mode=mode,
    )


def run_scratchpad_zero_vs_nan_differential(
    runner_fn: Callable[[bytes], bytes],
    scratch_nbytes: int,
    *,
    elem_bytes: int = 4,
    observe_same_buffer: bool = False,
) -> UninitDiffReport:
    """Run an A/B/A/B zero-vs-qNaN scratchpad probe via `runner_fn(scratch_bytes) -> out_bytes`."""
    buf_zero = make_poison_buffer(scratch_nbytes, SCRATCH_ZERO_BYTES)
    buf_qnan = make_poison_buffer(scratch_nbytes, SCRATCH_QNAN_BYTES)
    z1 = bytes(runner_fn(buf_zero))
    n1 = bytes(runner_fn(buf_qnan))
    z2 = bytes(runner_fn(buf_zero))
    n2 = bytes(runner_fn(buf_qnan))
    if observe_same_buffer:
        return analyze_ab_ab_outputs(
            z1,
            n1,
            z2,
            n2,
            poison_a=buf_zero,
            poison_b=buf_qnan,
            elem_bytes=elem_bytes,
            mode="zero_vs_nan",
        )
    return analyze_scratchpad_zero_vs_nan(z1, n1, z2, n2, elem_bytes=elem_bytes)


def to_suspect_findings(
    kernel: str,
    buffer_index: int,
    report: UninitDiffReport,
    *,
    dispatch_origin: str = "",
) -> list[Finding]:
    """Convert an `UninitDiffReport` into strictly `SUSPECT` findings.

    Zero-FP rule: never emits higher tiers, and emits nothing for clean or nondeterministic runs.
    """
    if not report.deterministic or report.nondeterministic or not report.outputs_differ:
        return []

    findings: list[Finding] = []
    if report.unwritten_spans:
        spans_s = _fmt_spans(report.unwritten_spans)
        findings.append(Finding(
            kind="unwritten-output",
            tier=SUSPECT,
            kernel=kernel,
            dispatch_origin=dispatch_origin,
            address=f"buffer({buffer_index}) {spans_s}",
            message=(
                f"A/B/A/B output-completeness check ({report.mode}): buffer({buffer_index}) left "
                f"{report.unwritten_bytes}/{report.nbytes} byte(s) unwritten at {spans_s} "
                f"(deterministic across A/B/A/B)"
            ),
            details={
                "source": "uninit-diff",
                "mode": report.mode,
                "buffer_index": buffer_index,
                "nbytes": report.nbytes,
                "unwritten_bytes": report.unwritten_bytes,
                "unwritten_spans": [list(s) for s in report.unwritten_spans],
                "abab_stable": True,
            },
        ))

    if report.uninit_dependent_spans:
        spans_s = _fmt_spans(report.uninit_dependent_spans)
        nan_note = ", NaN propagated" if report.nan_propagated else ""
        findings.append(Finding(
            kind="uninit-read",
            tier=SUSPECT,
            kernel=kernel,
            dispatch_origin=dispatch_origin,
            address=f"buffer({buffer_index}) {spans_s}",
            message=(
                f"A/B/A/B uninitialized-buffer check ({report.mode}): buffer({buffer_index}) "
                f"mutated output depends deterministically on initial poison at {spans_s} "
                f"({report.uninit_dependent_bytes}/{report.nbytes} byte(s){nan_note})"
            ),
            details={
                "source": "uninit-diff",
                "mode": report.mode,
                "buffer_index": buffer_index,
                "nbytes": report.nbytes,
                "uninit_dependent_bytes": report.uninit_dependent_bytes,
                "uninit_dependent_spans": [list(s) for s in report.uninit_dependent_spans],
                "nan_propagated": report.nan_propagated,
                "abab_stable": True,
            },
        ))

    return findings


def view_offset_perturbations(elem_bytes: int, total_bytes: int) -> list[dict]:
    """Generate `offset_1elem`, `offset_16b`, and `padded_stride` view-offset layouts.

    Used by both `airlean.fuzz.shapes` and `airlean.checks.kernel.build_view_offset_variants`
    for misaligned vector-load, base-offset, and stride-padding-leak testing.
    """
    if isinstance(elem_bytes, bool) or not isinstance(elem_bytes, int) or elem_bytes < 1:
        raise ValueError(f"elem_bytes must be a positive integer, got {elem_bytes!r}")
    if isinstance(total_bytes, bool) or not isinstance(total_bytes, int) or total_bytes < 0:
        raise ValueError(f"total_bytes must be a non-negative integer, got {total_bytes!r}")
    if total_bytes == 0:
        return []

    num_elems = max(1, total_bytes // elem_bytes)
    if num_elems >= 2:
        rows = 2
        row_elems = num_elems // 2
        row_bytes = row_elems * elem_bytes
    else:
        rows = 1
        row_bytes = total_bytes
    stride_pad_bytes = elem_bytes
    stride_bytes = row_bytes + stride_pad_bytes
    padded_alloc_bytes = total_bytes + rows * stride_pad_bytes

    return [
        {
            "name": "offset_1elem",
            "offset_bytes": elem_bytes,
            "logical_bytes": total_bytes,
            "alloc_bytes": elem_bytes + total_bytes,
            "elem_bytes": elem_bytes,
            "rows": 1,
            "row_bytes": total_bytes,
            "stride_bytes": total_bytes,
            "stride_pad_bytes": 0,
            "reason": "1-element view offset for misaligned vector-load and prefix-underflow testing",
        },
        {
            "name": "offset_16b",
            "offset_bytes": 16,
            "logical_bytes": total_bytes,
            "alloc_bytes": 16 + total_bytes,
            "elem_bytes": elem_bytes,
            "rows": 1,
            "row_bytes": total_bytes,
            "stride_bytes": total_bytes,
            "stride_pad_bytes": 0,
            "reason": "16-byte nonzero view offset for base-offset and prefix-leak testing",
        },
        {
            "name": "padded_stride",
            "offset_bytes": 0,
            "logical_bytes": total_bytes,
            "alloc_bytes": padded_alloc_bytes,
            "elem_bytes": elem_bytes,
            "rows": rows,
            "row_bytes": row_bytes,
            "stride_bytes": stride_bytes,
            "stride_pad_bytes": stride_pad_bytes,
            "reason": "row-padded stride layout for misaligned row-stride and padding-leak testing",
        },
    ]
