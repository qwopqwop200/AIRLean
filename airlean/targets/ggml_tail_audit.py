"""Quantized tail-block audit matrix generator for llama.cpp / ggml and NVFP4 kernels.

Synthesizes non-multiple row, column, and batch tile dimensions specifically targeting
tail-handling bugs in quantized GEMV / GEMM / `MUL_MAT_ID` / `GET_ROWS` Metal kernels:

* Odd / non-multiple output row counts: `ne01 = k * stride + 1` (and `k * stride - 1`, `1`)
  across kernel row tile strides (`4, 8, 16, 32, 64`).
* Super-block plus partial-block inner dimensions: `ne00 = QK_K + 32` (`288`), `ne00 = QK_K + qk`,
  and single-block `ne00 = qk`. Note that for `QK_K = 256` formats (`Q4_K`, `Q6_K`, `IQ4_XS`,
  `IQ2_XXS`), `ne00 = QK_K + 32 = 288` is explicitly tagged `k_aligned=False` so harness callers
  can test clean rejection / bounds-guarding separately from valid-K tail-row execution.
* Supported formats: `Q4_K`, `Q6_K`, `IQ4_XS`, `IQ2_XXS`, `Q8_0`, `NVFP4`.

Dev-only target matrix generator: never emits verdicts on its own.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from collections.abc import Iterable
from dataclasses import asdict, dataclass
from typing import Any

QK_K: int = 256


@dataclass(frozen=True)
class QuantBlockMeta:
    """Block geometry metadata for a quantized weight format."""

    name: str
    qk: int
    block_bytes: int
    row_strides: tuple[int, ...]
    batch_tails: tuple[int, ...]
    ggml_type: str


QUANT_SPECS: dict[str, QuantBlockMeta] = {
    "Q4_K": QuantBlockMeta(
        name="Q4_K",
        qk=256,
        block_bytes=144,
        row_strides=(4, 8, 16, 32, 64),
        batch_tails=(1, 5, 17, 33),
        ggml_type="q4_K",
    ),
    "Q6_K": QuantBlockMeta(
        name="Q6_K",
        qk=256,
        block_bytes=210,
        row_strides=(4, 8, 16, 32, 64),
        batch_tails=(1, 5, 17, 33),
        ggml_type="q6_K",
    ),
    "IQ4_XS": QuantBlockMeta(
        name="IQ4_XS",
        qk=256,
        block_bytes=136,
        row_strides=(4, 8, 16, 32),
        batch_tails=(1, 5, 17),
        ggml_type="iq4_xs",
    ),
    "IQ2_XXS": QuantBlockMeta(
        name="IQ2_XXS",
        qk=256,
        block_bytes=66,
        row_strides=(4, 8, 16, 32),
        batch_tails=(1, 5, 17),
        ggml_type="iq2_xxs",
    ),
    "Q8_0": QuantBlockMeta(
        name="Q8_0",
        qk=32,
        block_bytes=34,
        row_strides=(4, 8, 16, 32, 64),
        batch_tails=(1, 5, 17, 33),
        ggml_type="q8_0",
    ),
    "NVFP4": QuantBlockMeta(
        name="NVFP4",
        qk=16,
        block_bytes=9,  # 16x4-bit nibbles (8 B) + 1x UE4M3 block scale (1 B)
        row_strides=(8, 16, 32, 64),
        batch_tails=(1, 5, 17, 33),
        ggml_type="nvfp4",
    ),
}

DEFAULT_FORMATS: tuple[str, ...] = ("Q4_K", "Q6_K", "IQ4_XS", "IQ2_XXS", "Q8_0", "NVFP4")
DEFAULT_OPS: tuple[str, ...] = ("MUL_MAT", "MUL_MAT_ID")


@dataclass(frozen=True)
class TailAuditCase:
    """One quantized tail-block audit test case."""

    quant_type: str
    op: str
    ne00: int  # inner K dimension (elements per row)
    ne01: int  # output rows (M / N)
    ne11: int  # batch / token columns (1 = mul_mv, >1 = mul_mm)
    tile_stride: int
    k_aligned: bool
    tail_kind: str
    blocks_per_row: int
    row_bytes: int
    tbo_filter: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _make_case(
    spec: QuantBlockMeta,
    *,
    op: str,
    ne00: int,
    ne01: int,
    ne11: int,
    tile_stride: int,
    tail_kind: str,
) -> TailAuditCase:
    k_aligned = (ne00 % spec.qk) == 0
    blocks_per_row = (ne00 + spec.qk - 1) // spec.qk
    row_bytes = blocks_per_row * spec.block_bytes
    tbo_filter = f"type_a={spec.ggml_type},ne00={ne00},ne01={ne01},ne11={ne11}"
    return TailAuditCase(
        quant_type=spec.name,
        op=op,
        ne00=ne00,
        ne01=ne01,
        ne11=ne11,
        tile_stride=tile_stride,
        k_aligned=k_aligned,
        tail_kind=tail_kind,
        blocks_per_row=blocks_per_row,
        row_bytes=row_bytes,
        tbo_filter=tbo_filter,
    )


def generate_tail_cases(
    formats: Iterable[str] | None = None,
    *,
    ops: Iterable[str] = DEFAULT_OPS,
    k_multipliers: tuple[int, ...] = (1, 2),
    include_unaligned_k: bool = True,
) -> list[TailAuditCase]:
    """Generate the quantized tail-block audit matrix across requested formats and ops.

    For each format:
    1. Odd-row tail cases (`ne01 = k * stride + 1` and `stride - 1`) at aligned `ne00` (`QK_K`
       and `QK_K + spec.qk` when `spec.qk < QK_K`, else `QK_K` and `2 * QK_K`).
    2. `ne00 = QK_K + 32` (`288`) super-block + 32-elem tail cases (aligned for `Q8_0` and `NVFP4`,
       explicitly marked `k_aligned=False` for 256-elem K-quants when `include_unaligned_k=True`).
    3. Single-row boundary (`ne01 = 1`) and non-multiple batch tile (`ne11 ∈ {1, 5, 17, 33}`).
    """
    fmt_list = list(DEFAULT_FORMATS if formats is None else formats)
    op_list = list(ops)
    cases: list[TailAuditCase] = []
    seen: set[tuple[str, str, int, int, int]] = set()

    def _add(c: TailAuditCase) -> None:
        key = (c.quant_type, c.op, c.ne00, c.ne01, c.ne11)
        if key not in seen:
            seen.add(key)
            cases.append(c)

    for fmt in fmt_list:
        if fmt not in QUANT_SPECS:
            raise ValueError(f"unknown quant format {fmt!r}; expected one of {sorted(QUANT_SPECS)}")
        spec = QUANT_SPECS[fmt]
        aligned_k_base = max(QK_K, spec.qk)
        k_plus_32 = QK_K + 32

        for op in op_list:
            # 1. Odd row tails: ne01 = k * stride + 1 across kernel tile strides
            for stride in spec.row_strides:
                for mult in k_multipliers:
                    ne01_plus = mult * stride + 1
                    _add(_make_case(
                        spec,
                        op=op,
                        ne00=aligned_k_base,
                        ne01=ne01_plus,
                        ne11=1,
                        tile_stride=stride,
                        tail_kind="odd_row_tail",
                    ))
                # Just-under-stride boundary (stride - 1)
                if stride > 1:
                    _add(_make_case(
                        spec,
                        op=op,
                        ne00=aligned_k_base,
                        ne01=stride - 1,
                        ne11=spec.batch_tails[1] if len(spec.batch_tails) > 1 else 1,
                        tile_stride=stride,
                        tail_kind="under_stride_tail",
                    ))

            # 2. Inner K = QK_K + 32 (= 288): aligned for Q8_0 (qk=32) & NVFP4 (qk=16),
            #    partial-superblock probe for QK_K=256 formats (k_aligned=False).
            if include_unaligned_k or (k_plus_32 % spec.qk == 0):
                for stride in (spec.row_strides[0], spec.row_strides[-1]):
                    _add(_make_case(
                        spec,
                        op=op,
                        ne00=k_plus_32,
                        ne01=stride + 1,
                        ne11=1,
                        tile_stride=stride,
                        tail_kind="k_superblock_plus_32",
                    ))

            # 3. Single-row boundary & non-multiple batch tile tails (mul_mm paths)
            _add(_make_case(
                spec,
                op=op,
                ne00=aligned_k_base,
                ne01=1,
                ne11=1,
                tile_stride=spec.row_strides[0],
                tail_kind="single_row_boundary",
            ))
            for ne11 in spec.batch_tails[1:]:
                _add(_make_case(
                    spec,
                    op=op,
                    ne00=aligned_k_base,
                    ne01=spec.row_strides[0] * 2 + 1,
                    ne11=ne11,
                    tile_stride=spec.row_strides[0],
                    tail_kind="batch_tile_tail",
                ))

    return cases


def generate_matrix_summary(cases: list[TailAuditCase]) -> dict[str, Any]:
    """Summarize counts by format, op, tail kind, and K alignment."""
    return {
        "total_cases": len(cases),
        "by_format": dict(Counter(c.quant_type for c in cases)),
        "by_op": dict(Counter(c.op for c in cases)),
        "by_tail_kind": dict(Counter(c.tail_kind for c in cases)),
        "k_aligned": sum(1 for c in cases if c.k_aligned),
        "k_unaligned": sum(1 for c in cases if not c.k_aligned),
    }


def to_jsonl(cases: list[TailAuditCase]) -> str:
    """Serialize cases to newline-delimited JSON."""
    return "".join(json.dumps(c.to_dict()) + "\n" for c in cases)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate quantized tail-block audit matrix.")
    ap.add_argument(
        "--formats",
        default=",".join(DEFAULT_FORMATS),
        help="Comma-separated quant formats (default: all 6).",
    )
    ap.add_argument(
        "--ops",
        default=",".join(DEFAULT_OPS),
        help="Comma-separated ggml ops (default: MUL_MAT,MUL_MAT_ID).",
    )
    ap.add_argument(
        "--aligned-k-only",
        action="store_true",
        help="Omit ne00=QK_K+32 cases where ne00 is not divisible by qk.",
    )
    ap.add_argument("--summary", action="store_true", help="Print JSON summary instead of cases.")
    args = ap.parse_args(argv)

    fmts = [x.strip() for x in args.formats.split(",") if x.strip()]
    ops = [x.strip() for x in args.ops.split(",") if x.strip()]
    cases = generate_tail_cases(fmts, ops=ops, include_unaligned_k=not args.aligned_k_only)
    if args.summary:
        sys.stdout.write(json.dumps(generate_matrix_summary(cases), indent=2) + "\n")
    else:
        sys.stdout.write(to_jsonl(cases))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
