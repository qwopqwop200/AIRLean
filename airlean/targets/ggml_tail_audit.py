"""Quantized tail-block audit matrix generator for llama.cpp / ggml and NVFP4 kernels (dev-only)."""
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
    name: str
    qk: int
    block_bytes: int
    row_strides: tuple[int, ...]
    batch_tails: tuple[int, ...]
    ggml_type: str


QUANT_SPECS: dict[str, QuantBlockMeta] = {
    "Q4_K": QuantBlockMeta("Q4_K", 256, 144, (4, 8, 16, 32, 64), (1, 5, 17, 33), "q4_K"),
    "Q6_K": QuantBlockMeta("Q6_K", 256, 210, (4, 8, 16, 32, 64), (1, 5, 17, 33), "q6_K"),
    "IQ4_XS": QuantBlockMeta("IQ4_XS", 256, 136, (4, 8, 16, 32), (1, 5, 17), "iq4_xs"),
    "IQ2_XXS": QuantBlockMeta("IQ2_XXS", 256, 66, (4, 8, 16, 32), (1, 5, 17), "iq2_xxs"),
    "Q8_0": QuantBlockMeta("Q8_0", 32, 34, (4, 8, 16, 32, 64), (1, 5, 17, 33), "q8_0"),
    "NVFP4": QuantBlockMeta("NVFP4", 16, 9, (8, 16, 32, 64), (1, 5, 17, 33), "nvfp4"),
}

DEFAULT_FORMATS: tuple[str, ...] = ("Q4_K", "Q6_K", "IQ4_XS", "IQ2_XXS", "Q8_0", "NVFP4")
DEFAULT_OPS: tuple[str, ...] = ("MUL_MAT", "MUL_MAT_ID")


@dataclass(frozen=True)
class TailAuditCase:
    quant_type: str
    op: str
    ne00: int
    ne01: int
    ne11: int
    tile_stride: int
    k_aligned: bool
    tail_kind: str
    blocks_per_row: int
    row_bytes: int
    tbo_filter: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _make_case(
    spec: QuantBlockMeta, *, op: str, ne00: int, ne01: int, ne11: int, tile_stride: int, tail_kind: str
) -> TailAuditCase:
    blocks = (ne00 + spec.qk - 1) // spec.qk
    return TailAuditCase(
        spec.name, op, ne00, ne01, ne11, tile_stride, (ne00 % spec.qk) == 0, tail_kind, blocks,
        blocks * spec.block_bytes, f"type_a={spec.ggml_type},ne00={ne00},ne01={ne01},ne11={ne11}",
    )


def generate_tail_cases(
    formats: Iterable[str] | None = None,
    *,
    ops: Iterable[str] = DEFAULT_OPS,
    k_multipliers: tuple[int, ...] = (1, 2),
    include_unaligned_k: bool = True,
) -> list[TailAuditCase]:
    cases: list[TailAuditCase] = []
    seen: set[tuple[str, str, int, int, int]] = set()

    def _add(c: TailAuditCase) -> None:
        key = (c.quant_type, c.op, c.ne00, c.ne01, c.ne11)
        if key not in seen:
            seen.add(key)
            cases.append(c)

    for fmt in (DEFAULT_FORMATS if formats is None else formats):
        if fmt not in QUANT_SPECS:
            raise ValueError(f"unknown quant format {fmt!r}; expected one of {sorted(QUANT_SPECS)}")
        spec = QUANT_SPECS[fmt]
        k_base, k_plus_32 = max(QK_K, spec.qk), QK_K + 32
        for op in ops:
            for stride in spec.row_strides:
                for mult in k_multipliers:
                    _add(_make_case(spec, op=op, ne00=k_base, ne01=mult * stride + 1, ne11=1, tile_stride=stride, tail_kind="odd_row_tail"))
                if stride > 1:
                    bt = spec.batch_tails[1] if len(spec.batch_tails) > 1 else 1
                    _add(_make_case(spec, op=op, ne00=k_base, ne01=stride - 1, ne11=bt, tile_stride=stride, tail_kind="under_stride_tail"))
            if include_unaligned_k or (k_plus_32 % spec.qk == 0):
                for stride in (spec.row_strides[0], spec.row_strides[-1]):
                    _add(_make_case(spec, op=op, ne00=k_plus_32, ne01=stride + 1, ne11=1, tile_stride=stride, tail_kind="k_superblock_plus_32"))
            _add(_make_case(spec, op=op, ne00=k_base, ne01=1, ne11=1, tile_stride=spec.row_strides[0], tail_kind="single_row_boundary"))
            for ne11 in spec.batch_tails[1:]:
                _add(_make_case(spec, op=op, ne00=k_base, ne01=spec.row_strides[0] * 2 + 1, ne11=ne11, tile_stride=spec.row_strides[0], tail_kind="batch_tile_tail"))
    return cases


def generate_matrix_summary(cases: list[TailAuditCase]) -> dict[str, Any]:
    return {
        "total_cases": len(cases),
        "by_format": dict(Counter(c.quant_type for c in cases)),
        "by_op": dict(Counter(c.op for c in cases)),
        "by_tail_kind": dict(Counter(c.tail_kind for c in cases)),
        "k_aligned": sum(1 for c in cases if c.k_aligned),
        "k_unaligned": sum(1 for c in cases if not c.k_aligned),
    }


def to_jsonl(cases: list[TailAuditCase]) -> str:
    return "".join(json.dumps(c.to_dict()) + "\n" for c in cases)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate quantized tail-block audit matrix.")
    ap.add_argument("--formats", default=",".join(DEFAULT_FORMATS))
    ap.add_argument("--ops", default=",".join(DEFAULT_OPS))
    ap.add_argument("--aligned-k-only", action="store_true")
    ap.add_argument("--summary", action="store_true")
    args = ap.parse_args(argv)
    cases = generate_tail_cases(
        [x.strip() for x in args.formats.split(",") if x.strip()],
        ops=[x.strip() for x in args.ops.split(",") if x.strip()],
        include_unaligned_k=not args.aligned_k_only,
    )
    sys.stdout.write((json.dumps(generate_matrix_summary(cases), indent=2) + "\n") if args.summary else to_jsonl(cases))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
