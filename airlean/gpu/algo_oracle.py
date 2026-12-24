"""Shipped runner for parallel algorithm oracles (sort, scan, histogram, stream compaction).

Implements A/B/A/B determinism replay + pure-Lean oracle verification (`AIRLean.Verdict.SortCheck`
and `AIRLean.Verdict.AlgoOracle`) following AIRLean's Zero-FP rule ("Python searches, Lean decides"):

* **A/B/A/B determinism replay**: executes `[A1, B1, A2, B2]` where `A` is the target input and `B`
  is a distinct perturbation input so stale threadgroup/scratch state leaking between launches is
  caught deterministically. Non-deterministic outputs (`A1 != A2` or `B1 != B2`) are reported as
  `SUSPECT` (`algo-nondeterministic`) rather than misattributed to an algorithmic bug.
* **Lean oracle verification**: deterministic outputs are verified directly in Lean against
  `SortCheck.checkSort` / `SortCheck.checkTopK` / `AlgoOracle.checkScan` /
  `AlgoOracle.checkHistogram` / `AlgoOracle.checkCompact`, returning `CONFIRMED` with the exact
  Lean counterexample witness when the algorithmic contract is violated.
"""
from __future__ import annotations

import shutil
import struct
import subprocess
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from airlean.dispatch import CONFIRMED, SUSPECT, Finding

AlgoKind = Literal["sort", "topk", "scan", "histogram", "compact"]
KeyOrderName = Literal["u32", "s32", "u64", "s64", "f32Total", "f64Total"]
ScanMode = Literal["inclusive", "exclusive"]


@dataclass(frozen=True)
class KVItem:
    """One key-value item for sort / top-k oracle verification."""

    key_bits: int
    orig_idx: int
    payload: int = 0


@dataclass(frozen=True)
class AbabReplayResult:
    """Outcome of an A/B/A/B determinism replay sequence."""

    deterministic: bool
    a1: Any
    b1: Any
    a2: Any
    b2: Any
    mismatch_side: str | None = None


@dataclass(frozen=True)
class AlgoOracleVerdict:
    """Structured result of an algorithmic oracle run."""

    algo: AlgoKind
    status: Literal["pass", "confirmed", "suspect"]
    deterministic: bool
    lean_verified: bool
    witness: str | None = None
    finding: Finding | None = None
    details: dict[str, Any] = field(default_factory=dict)


def float32_to_u32(val: float) -> int:
    """Encode a Python float as raw IEEE binary32 bits."""
    return int(struct.unpack("<I", struct.pack("<f", float(val)))[0])


def float64_to_u64(val: float) -> int:
    """Encode a Python float as raw IEEE binary64 bits."""
    return int(struct.unpack("<Q", struct.pack("<d", float(val)))[0])


def run_abab_replay(
    runner: Callable[[Any], Any],
    input_a: Any,
    input_b: Any,
) -> AbabReplayResult:
    """Execute `[A1, B1, A2, B2]` and check exact repeatability of both `A` and `B`."""
    a1 = runner(input_a)
    b1 = runner(input_b)
    a2 = runner(input_a)
    b2 = runner(input_b)
    if a1 != a2:
        return AbabReplayResult(False, a1, b1, a2, b2, mismatch_side="A")
    if b1 != b2:
        return AbabReplayResult(False, a1, b1, a2, b2, mismatch_side="B")
    return AbabReplayResult(True, a1, b1, a2, b2, mismatch_side=None)


def _lean_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "lean"


def _run_lean_eval(snippet: str, *, lean_dir: Path | None = None, timeout_s: float = 120.0) -> str:
    """Evaluate a pure-Lean snippet via `lake env lean --stdin` and return stdout."""
    cwd = lean_dir or _lean_dir()
    if shutil.which("lake") is None:
        raise RuntimeError("lake executable not found on PATH")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean oracle execution failed:\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def _lean_kv_list(items: Sequence[KVItem]) -> str:
    elems = [
        f"{{ keyBits := ({it.key_bits & 0xFFFFFFFFFFFFFFFF} : UInt64), "
        f"origIdx := {int(it.orig_idx)}, "
        f"payload := ({it.payload & 0xFFFFFFFFFFFFFFFF} : UInt64) }}"
        for it in items
    ]
    return "[" + ", ".join(elems) + "]"


def _lean_int_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(f"({int(v)} : Int)" for v in vals) + "]"


def _lean_nat_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def _lean_bool_list(vals: Sequence[bool]) -> str:
    return "[" + ", ".join("true" if v else "false" for v in vals) + "]"


def _parse_verdict_line(stdout: str, prefix: str = "VERDICT:") -> str:
    for line in stdout.splitlines():
        if line.startswith(prefix):
            return line[len(prefix):].strip()
    raise RuntimeError(f"Missing `{prefix}` line in Lean output:\n{stdout}")


def verify_sort_with_lean(
    inp: Sequence[KVItem],
    out: Sequence[KVItem],
    *,
    order: KeyOrderName = "u32",
    require_stable: bool = False,
    lean_dir: Path | None = None,
) -> tuple[bool, str | None]:
    """Verify key-value sort output directly with `AIRLean.Verdict.SortCheck.checkSort`."""
    stable_s = "true" if require_stable else "false"
    snippet = (
        "import AIRLean.Verdict.SortCheck\n"
        "open AIRLean.Verdict.SortCheck\n"
        f"def _inp : List KVEntry := {_lean_kv_list(inp)}\n"
        f"def _out : List KVEntry := {_lean_kv_list(out)}\n"
        "#eval do\n"
        f"  match checkSort .{order} {stable_s} _inp _out with\n"
        "  | .ok => IO.println \"VERDICT:OK\"\n"
        "  | .failed w => IO.println s!\"VERDICT:FAIL:{reprStr w}\"\n"
    )
    res = _parse_verdict_line(_run_lean_eval(snippet, lean_dir=lean_dir))
    if res == "OK":
        return True, None
    return False, res.removeprefix("FAIL:")


def verify_scan_with_lean(
    inp: Sequence[int],
    out: Sequence[int],
    *,
    mode: ScanMode = "inclusive",
    lean_dir: Path | None = None,
) -> tuple[bool, str | None]:
    """Verify prefix scan output directly with `AIRLean.Verdict.AlgoOracle.checkScan`."""
    snippet = (
        "import AIRLean.Verdict.AlgoOracle\n"
        "open AIRLean.Verdict.AlgoOracle\n"
        f"def _inp : List Int := {_lean_int_list(inp)}\n"
        f"def _out : List Int := {_lean_int_list(out)}\n"
        "#eval do\n"
        f"  match checkScan .{mode} _inp _out with\n"
        "  | none => IO.println \"VERDICT:OK\"\n"
        "  | some w => IO.println s!\"VERDICT:FAIL:{reprStr w}\"\n"
    )
    res = _parse_verdict_line(_run_lean_eval(snippet, lean_dir=lean_dir))
    if res == "OK":
        return True, None
    return False, res.removeprefix("FAIL:")


def verify_histogram_with_lean(
    num_bins: int,
    inp: Sequence[int],
    bins: Sequence[int],
    *,
    lean_dir: Path | None = None,
) -> tuple[bool, str | None]:
    """Verify histogram bin counts and conservation with `AIRLean.Verdict.AlgoOracle.checkHistogram`."""
    snippet = (
        "import AIRLean.Verdict.AlgoOracle\n"
        "open AIRLean.Verdict.AlgoOracle\n"
        f"def _inp : List Nat := {_lean_nat_list(inp)}\n"
        f"def _bins : List Nat := {_lean_nat_list(bins)}\n"
        "#eval do\n"
        f"  match checkHistogram {int(num_bins)} _inp _bins with\n"
        "  | none => IO.println \"VERDICT:OK\"\n"
        "  | some w => IO.println s!\"VERDICT:FAIL:{reprStr w}\"\n"
    )
    res = _parse_verdict_line(_run_lean_eval(snippet, lean_dir=lean_dir))
    if res == "OK":
        return True, None
    return False, res.removeprefix("FAIL:")


def verify_compact_with_lean(
    inp: Sequence[int],
    mask: Sequence[bool],
    out: Sequence[int],
    *,
    lean_dir: Path | None = None,
) -> tuple[bool, str | None]:
    """Verify stream compaction output with `AIRLean.Verdict.AlgoOracle.checkCompact`."""
    snippet = (
        "import AIRLean.Verdict.AlgoOracle\n"
        "open AIRLean.Verdict.AlgoOracle\n"
        f"def _inp : List Int := {_lean_int_list(inp)}\n"
        f"def _mask : List Bool := {_lean_bool_list(mask)}\n"
        f"def _out : List Int := {_lean_int_list(out)}\n"
        "#eval do\n"
        "  match checkCompact _inp _mask _out with\n"
        "  | none => IO.println \"VERDICT:OK\"\n"
        "  | some w => IO.println s!\"VERDICT:FAIL:{reprStr w}\"\n"
    )
    res = _parse_verdict_line(_run_lean_eval(snippet, lean_dir=lean_dir))
    if res == "OK":
        return True, None
    return False, res.removeprefix("FAIL:")


def _make_nondet_verdict(algo: AlgoKind, kernel: str, abab: AbabReplayResult) -> AlgoOracleVerdict:
    msg = (
        f"A/B/A/B determinism replay failed on input {abab.mismatch_side} for `{algo}`: "
        "repeated GPU runs returned different outputs"
    )
    finding = Finding(
        kind="algo-nondeterministic",
        tier=SUSPECT,
        kernel=kernel,
        message=msg,
        details={"algo": algo, "mismatch_side": abab.mismatch_side},
    )
    return AlgoOracleVerdict(
        algo=algo,
        status="suspect",
        deterministic=False,
        lean_verified=False,
        witness=f"nondeterministic:{abab.mismatch_side}",
        finding=finding,
        details={"mismatch_side": abab.mismatch_side},
    )


def run_sort_oracle(
    runner: Callable[[list[KVItem]], list[KVItem]],
    input_a: Sequence[KVItem],
    input_b: Sequence[KVItem],
    *,
    order: KeyOrderName = "u32",
    require_stable: bool = False,
    kernel: str = "gpu_sort",
    lean_dir: Path | None = None,
) -> AlgoOracleVerdict:
    """Run A/B/A/B determinism replay + Lean `SortCheck` oracle verification."""
    a_list = list(input_a)
    b_list = list(input_b)
    abab = run_abab_replay(runner, a_list, b_list)
    if not abab.deterministic:
        return _make_nondet_verdict("sort", kernel, abab)
    ok_a, wit_a = verify_sort_with_lean(
        a_list, abab.a1, order=order, require_stable=require_stable, lean_dir=lean_dir
    )
    if not ok_a:
        finding = Finding(
            kind="algo-sort-contract-violation",
            tier=CONFIRMED,
            kernel=kernel,
            message=f"Lean SortCheck confirmed sort bug ({order}): {wit_a}",
            details={"algo": "sort", "order": order, "witness": wit_a, "lean": "SortCheck.checkSort"},
        )
        return AlgoOracleVerdict("sort", "confirmed", True, True, wit_a, finding, {"input": "A"})
    ok_b, wit_b = verify_sort_with_lean(
        b_list, abab.b1, order=order, require_stable=require_stable, lean_dir=lean_dir
    )
    if not ok_b:
        finding = Finding(
            kind="algo-sort-contract-violation",
            tier=CONFIRMED,
            kernel=kernel,
            message=f"Lean SortCheck confirmed sort bug on perturbation input B ({order}): {wit_b}",
            details={"algo": "sort", "order": order, "witness": wit_b, "lean": "SortCheck.checkSort"},
        )
        return AlgoOracleVerdict("sort", "confirmed", True, True, wit_b, finding, {"input": "B"})
    return AlgoOracleVerdict("sort", "pass", True, True, None, None, {"order": order})


def run_scan_oracle(
    runner: Callable[[list[int]], list[int]],
    input_a: Sequence[int],
    input_b: Sequence[int],
    *,
    mode: ScanMode = "inclusive",
    kernel: str = "gpu_scan",
    lean_dir: Path | None = None,
) -> AlgoOracleVerdict:
    """Run A/B/A/B determinism replay + Lean `AlgoOracle.checkScan` verification."""
    a_list = [int(x) for x in input_a]
    b_list = [int(x) for x in input_b]
    abab = run_abab_replay(runner, a_list, b_list)
    if not abab.deterministic:
        return _make_nondet_verdict("scan", kernel, abab)
    for label, inp, out in (("A", a_list, abab.a1), ("B", b_list, abab.b1)):
        ok, wit = verify_scan_with_lean(inp, out, mode=mode, lean_dir=lean_dir)
        if not ok:
            finding = Finding(
                kind="algo-scan-contract-violation",
                tier=CONFIRMED,
                kernel=kernel,
                message=f"Lean AlgoOracle confirmed {mode} prefix-scan bug on input {label}: {wit}",
                details={"algo": "scan", "mode": mode, "witness": wit, "lean": "AlgoOracle.checkScan"},
            )
            return AlgoOracleVerdict("scan", "confirmed", True, True, wit, finding, {"input": label})
    return AlgoOracleVerdict("scan", "pass", True, True, None, None, {"mode": mode})


def run_histogram_oracle(
    runner: Callable[[list[int]], list[int]],
    num_bins: int,
    input_a: Sequence[int],
    input_b: Sequence[int],
    *,
    kernel: str = "gpu_histogram",
    lean_dir: Path | None = None,
) -> AlgoOracleVerdict:
    """Run A/B/A/B determinism replay + Lean `AlgoOracle.checkHistogram` conservation check."""
    a_list = [int(x) for x in input_a]
    b_list = [int(x) for x in input_b]
    abab = run_abab_replay(runner, a_list, b_list)
    if not abab.deterministic:
        return _make_nondet_verdict("histogram", kernel, abab)
    for label, inp, out in (("A", a_list, abab.a1), ("B", b_list, abab.b1)):
        ok, wit = verify_histogram_with_lean(num_bins, inp, out, lean_dir=lean_dir)
        if not ok:
            finding = Finding(
                kind="algo-histogram-conservation-violation",
                tier=CONFIRMED,
                kernel=kernel,
                message=f"Lean AlgoOracle confirmed histogram bug on input {label}: {wit}",
                details={
                    "algo": "histogram",
                    "num_bins": num_bins,
                    "witness": wit,
                    "lean": "AlgoOracle.checkHistogram",
                },
            )
            return AlgoOracleVerdict("histogram", "confirmed", True, True, wit, finding, {"input": label})
    return AlgoOracleVerdict("histogram", "pass", True, True, None, None, {"num_bins": num_bins})


def run_compact_oracle(
    runner: Callable[[tuple[list[int], list[bool]]], list[int]],
    input_a: tuple[Sequence[int], Sequence[bool]],
    input_b: tuple[Sequence[int], Sequence[bool]],
    *,
    kernel: str = "gpu_compact",
    lean_dir: Path | None = None,
) -> AlgoOracleVerdict:
    """Run A/B/A/B determinism replay + Lean `AlgoOracle.checkCompact` verification."""
    a_pair = ([int(x) for x in input_a[0]], [bool(m) for m in input_a[1]])
    b_pair = ([int(x) for x in input_b[0]], [bool(m) for m in input_b[1]])
    abab = run_abab_replay(runner, a_pair, b_pair)
    if not abab.deterministic:
        return _make_nondet_verdict("compact", kernel, abab)
    for label, (inp, mask), out in (("A", a_pair, abab.a1), ("B", b_pair, abab.b1)):
        ok, wit = verify_compact_with_lean(inp, mask, out, lean_dir=lean_dir)
        if not ok:
            finding = Finding(
                kind="algo-compact-contract-violation",
                tier=CONFIRMED,
                kernel=kernel,
                message=f"Lean AlgoOracle confirmed stream-compaction bug on input {label}: {wit}",
                details={"algo": "compact", "witness": wit, "lean": "AlgoOracle.checkCompact"},
            )
            return AlgoOracleVerdict("compact", "confirmed", True, True, wit, finding, {"input": label})
    return AlgoOracleVerdict("compact", "pass", True, True, None, None, {})
