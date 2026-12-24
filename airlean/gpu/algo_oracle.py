"""Parallel algorithm A/B/A/B oracles (sort, scan, histogram, compact) backed by `wavecheck`."""
from __future__ import annotations

import json
import struct
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from typing import Any, Literal

from airlean.dispatch import CONFIRMED, SUSPECT, Finding
from airlean.lean import wavecheck

AlgoKind = Literal["sort", "topk", "scan", "histogram", "compact"]
KeyOrderName = Literal["u32", "s32", "u64", "s64", "f32Total", "f64Total"]
ScanMode = Literal["inclusive", "exclusive"]
_ORDER_RPC = {"u32": "u32", "s32": "s32", "u64": "u64", "s64": "s64",
              "f32Total": "f32_total", "f64Total": "f64_total", "f32": "f32_total", "f64": "f64_total"}


@dataclass(frozen=True)
class KVItem:
    key_bits: int
    orig_idx: int
    payload: int = 0

    def to_rpc(self) -> dict[str, int]:
        return {"key_bits": self.key_bits & 0xFFFFFFFFFFFFFFFF,
                "orig_idx": int(self.orig_idx), "payload": self.payload & 0xFFFFFFFFFFFFFFFF}


@dataclass(frozen=True)
class AbabReplayResult:
    deterministic: bool
    a1: Any
    b1: Any
    a2: Any
    b2: Any
    mismatch_side: str | None = None


@dataclass(frozen=True)
class AlgoOracleVerdict:
    algo: AlgoKind
    status: Literal["pass", "confirmed", "suspect"]
    deterministic: bool
    lean_verified: bool
    witness: str | None = None
    finding: Finding | None = None
    details: dict[str, Any] = field(default_factory=dict)


def float32_to_u32(val: float) -> int:
    return int(struct.unpack("<I", struct.pack("<f", float(val)))[0])


def float64_to_u64(val: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", float(val)))[0])


def run_abab_replay(runner: Callable[[Any], Any], input_a: Any, input_b: Any) -> AbabReplayResult:
    a1, b1, a2, b2 = runner(input_a), runner(input_b), runner(input_a), runner(input_b)
    if a1 != a2:
        return AbabReplayResult(False, a1, b1, a2, b2, "A")
    if b1 != b2:
        return AbabReplayResult(False, a1, b1, a2, b2, "B")
    return AbabReplayResult(True, a1, b1, a2, b2, None)


def _rpc_verdict(ans: dict[str, Any]) -> tuple[bool, str | None]:
    return (True, None) if ans.get("ok") else (False, json.dumps(ans.get("witness"), sort_keys=True))


def verify_sort_with_lean(
    inp: Sequence[KVItem], out: Sequence[KVItem], *, order: KeyOrderName = "u32",
    require_stable: bool = False, **_kw: object,
) -> tuple[bool, str | None]:
    return _rpc_verdict(wavecheck.ask(
        "sort_check", order=_ORDER_RPC.get(order, order), require_stable=require_stable,
        input=[x.to_rpc() for x in inp], output=[x.to_rpc() for x in out],
    ))


def verify_scan_with_lean(
    inp: Sequence[int], out: Sequence[int], *, mode: ScanMode = "inclusive", **_kw: object,
) -> tuple[bool, str | None]:
    return _rpc_verdict(wavecheck.ask("algo_oracle", algo="scan", kind=mode, input=list(inp), output=list(out)))


def verify_histogram_with_lean(
    num_bins: int, inp: Sequence[int], bins: Sequence[int], **_kw: object,
) -> tuple[bool, str | None]:
    return _rpc_verdict(wavecheck.ask("algo_oracle", algo="histogram", num_bins=int(num_bins),
                                      input=list(inp), bins=list(bins)))


def verify_compact_with_lean(
    inp: Sequence[int], mask: Sequence[bool], out: Sequence[int], **_kw: object,
) -> tuple[bool, str | None]:
    return _rpc_verdict(wavecheck.ask("algo_oracle", algo="compact",
                                      input=list(inp), mask=[bool(m) for m in mask], output=list(out)))


def _run_checked(
    algo: AlgoKind, kernel: str, kind: str, runner: Callable[[Any], Any], in_a: Any, in_b: Any,
    checker: Callable[[Any, Any], tuple[bool, str | None]], extra: dict[str, Any],
) -> AlgoOracleVerdict:
    abab = run_abab_replay(runner, in_a, in_b)
    if not abab.deterministic:
        f = Finding(kind="algo-nondeterministic", tier=SUSPECT, kernel=kernel,
                    message=f"A/B/A/B replay nondeterministic on {abab.mismatch_side} for `{algo}`",
                    details={"algo": algo, "mismatch_side": abab.mismatch_side})
        return AlgoOracleVerdict(algo, "suspect", False, False, f"nondeterministic:{abab.mismatch_side}", f,
                                 {"mismatch_side": abab.mismatch_side})
    for label, inp, out in (("A", in_a, abab.a1), ("B", in_b, abab.b1)):
        ok, wit = checker(inp, out)
        if not ok:
            f = Finding(kind=kind, tier=CONFIRMED, kernel=kernel,
                        message=f"Lean confirmed {algo} violation on input {label}: {wit}",
                        details={"algo": algo, "witness": wit, **extra})
            return AlgoOracleVerdict(algo, "confirmed", True, True, wit, f, {"input": label, **extra})
    return AlgoOracleVerdict(algo, "pass", True, True, None, None, extra)


def run_sort_oracle(
    runner: Callable[[list[KVItem]], list[KVItem]], input_a: Sequence[KVItem], input_b: Sequence[KVItem], *,
    order: KeyOrderName = "u32", require_stable: bool = False, kernel: str = "gpu_sort", **_kw: object,
) -> AlgoOracleVerdict:
    return _run_checked(
        "sort", kernel, "algo-sort-contract-violation", runner, list(input_a), list(input_b),
        lambda i, o: verify_sort_with_lean(i, o, order=order, require_stable=require_stable), {"order": order},
    )


def run_scan_oracle(
    runner: Callable[[list[int]], list[int]], input_a: Sequence[int], input_b: Sequence[int], *,
    mode: ScanMode = "inclusive", kernel: str = "gpu_scan", **_kw: object,
) -> AlgoOracleVerdict:
    return _run_checked(
        "scan", kernel, "algo-scan-contract-violation", runner,
        [int(x) for x in input_a], [int(x) for x in input_b],
        lambda i, o: verify_scan_with_lean(i, o, mode=mode), {"mode": mode},
    )


def run_histogram_oracle(
    runner: Callable[[list[int]], list[int]], num_bins: int, input_a: Sequence[int], input_b: Sequence[int], *,
    kernel: str = "gpu_histogram", **_kw: object,
) -> AlgoOracleVerdict:
    return _run_checked(
        "histogram", kernel, "algo-histogram-conservation-violation", runner,
        [int(x) for x in input_a], [int(x) for x in input_b],
        lambda i, o: verify_histogram_with_lean(num_bins, i, o), {"num_bins": num_bins},
    )


def run_compact_oracle(
    runner: Callable[[tuple[list[int], list[bool]]], list[int]],
    input_a: tuple[Sequence[int], Sequence[bool]], input_b: tuple[Sequence[int], Sequence[bool]], *,
    kernel: str = "gpu_compact", **_kw: object,
) -> AlgoOracleVerdict:
    return _run_checked(
        "compact", kernel, "algo-compact-contract-violation", runner,
        ([int(x) for x in input_a[0]], [bool(m) for m in input_a[1]]),
        ([int(x) for x in input_b[0]], [bool(m) for m in input_b[1]]),
        lambda i, o: verify_compact_with_lean(i[0], i[1], o), {},
    )
