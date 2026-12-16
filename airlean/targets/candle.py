"""Rust `candle` Metal backend target driver.

Compiles or locates `candle` Rust test/harness binaries (via
`cargo test --features metal --no-run --message-format=json` or `--bin`), records the
compiled non-SIP Rust executables directly under the AIRLean recorder, and runs
stages A and B on the recorded Metal dispatches.

Named cases (`CANDLE_CASES`) map the three public candle benchmark rows:
  - `kquant_mul_mv`        (B-candle3863: K-quant q5_K / q6_K mul_mv OOB read)
  - `sdpa_causal_bd128`    (B-candle3852: causal SDPA steel_attention_float16_bd128 OOB read)
  - `matmul_strided_batch` (B-candle4033: matmul with non-flattenable batch dims)

Usage:
    python -m airlean.targets.candle --src /path/to/candle/candle-core [--only matmul_strided_batch]
    python -m airlean.targets.candle --bin /path/to/target/release/deps/metal_tests -- --nocapture
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from ..paths import OUT
from .driver import exit_status, log_row, uniquify_kernel_names

DEFAULT_TAG = "candle"


@dataclass(frozen=True)
class CandleCase:
    name: str
    bug: str
    test_filter: str
    expected_kinds: tuple[str, ...]
    description: str


CANDLE_CASES: dict[str, CandleCase] = {
    "kquant_mul_mv": CandleCase(
        name="kquant_mul_mv",
        bug="B-candle3863",
        test_filter="quantized",
        expected_kinds=("oob-read",),
        description="K-quant (q5_K, q6_K) mul_mv reading past src0",
    ),
    "sdpa_causal_bd128": CandleCase(
        name="sdpa_causal_bd128",
        bug="B-candle3852",
        test_filter="sdpa",
        expected_kinds=("oob-read",),
        description="causal SDPA steel_attention_float16_bd128 reading past K/V",
    ),
    "matmul_strided_batch": CandleCase(
        name="matmul_strided_batch",
        bug="B-candle4033",
        test_filter="matmul",
        expected_kinds=("oob-read",),
        description="matmul with non-flattenable batch dims using only stride[rank-3]",
    ),
}


def parse_cargo_test_executables(stdout: str) -> list[Path]:
    """Extract compiled test binary paths from `cargo test --no-run --message-format=json`."""
    exes: list[Path] = []
    seen: set[str] = set()
    for line in stdout.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        if msg.get("reason") != "compiler-artifact":
            continue
        exe = msg.get("executable")
        if exe and exe not in seen:
            seen.add(exe)
            exes.append(Path(exe))
    return exes


def discover_cargo_test_binaries(
    crate_dir: str | Path,
    *,
    features: tuple[str, ...] = ("metal",),
    package: str = "",
    test_target: str = "",
    release: bool = False,
    timeout: float = 600.0,
) -> list[Path]:
    """Build Rust tests without running them and return the compiled test executable paths."""
    cmd = ["cargo", "test", "--no-run", "--message-format=json"]
    if release:
        cmd.append("--release")
    if features:
        cmd += ["--features", ",".join(features)]
    if package:
        cmd += ["-p", package]
    if test_target:
        cmd += ["--test", test_target]
    proc = subprocess.run(
        cmd,
        cwd=str(crate_dir),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cargo test --no-run failed (rc={proc.returncode}): {proc.stderr[-800:]}")
    return parse_cargo_test_executables(proc.stdout)


def record_binary(
    exe: Path,
    root: Path,
    *,
    name: str,
    test_args: list[str] | None = None,
    cwd: Path | None = None,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
) -> dict:
    """Record a compiled Rust `candle` test or harness binary directly under AIRLean."""
    from ..record.recorder import record

    if not exe.is_file():
        raise FileNotFoundError(f"candle binary not found: {exe}")
    rec_path = root / "rec" / f"{name}.jsonl"
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    argv = [str(exe), *(test_args or [])]
    t0 = time.time()
    ds = record(
        argv,
        rec_path,
        snapshot=True,
        dedupe_n=2,
        snapshot_max=snapshot_max,
        check=False,
        timeout=timeout,
        cwd=str(cwd) if cwd is not None else None,
    )
    st = record.last_status
    (root / "rec" / f"{name}.stdout.txt").write_text(record.last_stdout, encoding="utf-8")
    (root / "rec" / f"{name}.stderr.txt").write_text(record.last_stderr, encoding="utf-8")
    return {
        "run": name,
        "binary": str(exe),
        "dispatches": len(ds),
        "kernels": len({d.kernel for d in ds}),
        "program_ok": st.ok(),
        "program": st.describe(),
        "secs": time.time() - t0,
    }


def analyze_recording(
    root: Path,
    *,
    name: str,
    workers: int = 4,
    sem_time_limit: float = 60.0,
    max_per_kernel: int = 4,
) -> dict:
    """Analyse a recorded candle session through stages A and B."""
    from ..analyze import Options, run_pipeline
    from ..dispatch import CONFIRMED, DEFINITE, load_jsonl
    from .ggml import select_per_kernel

    rec_path = root / "rec" / f"{name}.jsonl"
    if not rec_path.is_file():
        return {"run": name, "error": "no recording"}
    ds = load_jsonl(str(rec_path))
    for d in ds:
        d.origin = f"{name} {d.kernel} #{d.seq}"
    uniquify_kernel_names(ds)
    sel = select_per_kernel(ds, max_per_kernel)
    t0 = time.time()
    res = run_pipeline(
        ds,
        rec_path,
        Options(
            workers=workers,
            sem_time_limit=sem_time_limit,
            only=None if len(sel) == len(ds) else {d.key() for d in sel},
        ),
    )
    out_path = root / "findings" / f"{name}.jsonl"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        for f in res.findings:
            fh.write(json.dumps(f.to_dict(), default=str) + "\n")
    return {
        "run": name,
        "dispatches": len(ds),
        "analysed": len(sel),
        "kernels": len({d.kernel for d in ds}),
        "bugs": sum(f.tier in (CONFIRMED, DEFINITE) for f in res.findings),
        "stats": dict(res.stats),
        "tiers": Counter(f.tier for f in res.findings),
        "not_analysed": Counter(r for _, r in res.not_analysed).most_common(6),
        "secs": time.time() - t0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Record and analyse Rust candle Metal test binaries.")
    ap.add_argument("--src", default="", help="candle crate directory (builds tests via cargo test --no-run)")
    ap.add_argument("--bin", default="", help="compiled Rust test/harness binary to record directly")
    ap.add_argument("--package", default="candle-core", help="cargo package name (default: candle-core)")
    ap.add_argument("--test", dest="test_target", default="", help="optional cargo --test target name")
    ap.add_argument("--release", action="store_true", help="pass --release to cargo test --no-run")
    ap.add_argument("--only", default="", help="named case from CANDLE_CASES or cargo test filter")
    ap.add_argument("--list", action="store_true", help="list named candle cases and exit")
    ap.add_argument("--tag", default=DEFAULT_TAG)
    ap.add_argument("--no-record", action="store_true")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=60.0)
    ap.add_argument("--max-per-kernel", type=int, default=4)
    ap.add_argument("--snapshot-max", type=int, default=4 << 20)
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="extra arguments after -- passed to the test binary")
    args = ap.parse_args(argv)

    if args.list:
        for c in CANDLE_CASES.values():
            print(f"{c.name}\t{c.bug}\t{c.description}")
        return 0

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    root = OUT / "targets" / "candle" / args.tag
    root.mkdir(parents=True, exist_ok=True)
    log_path = root / "driver.log"
    rows: list[dict] = []

    case = CANDLE_CASES.get(args.only)
    run_filter = case.test_filter if case else args.only
    run_names: list[str] = []

    if not args.no_record:
        if args.bin:
            exes = [Path(args.bin)]
        elif args.src:
            try:
                exes = discover_cargo_test_binaries(
                    args.src,
                    package=args.package,
                    test_target=args.test_target,
                    release=args.release,
                    timeout=args.timeout,
                )
            except Exception as exc:
                r = {"run": args.only or "cargo-build", "error": f"build: {exc}"[:2000]}
                rows.append(r)
                log_row(log_path, "record", r, 100000)
                return exit_status(rows, 0)
        else:
            print("error: pass --src CRATE_DIR or --bin RUST_TEST_BINARY (or --list)", file=sys.stderr)
            return 2

        for idx, exe in enumerate(exes):
            rname = (case.name if case else exe.stem) + (f"_{idx}" if len(exes) > 1 else "")
            run_names.append(rname)
            targs = ([run_filter] if run_filter else []) + extra
            try:
                r = record_binary(
                    exe,
                    root,
                    name=rname,
                    test_args=targs,
                    cwd=Path(args.src) if args.src else None,
                    snapshot_max=args.snapshot_max,
                    timeout=args.timeout,
                )
            except Exception as exc:
                r = {"run": rname, "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(r)
            log_row(log_path, "record", r, 100000)
    else:
        run_names = [p.stem for p in sorted((root / "rec").glob("*.jsonl")) if not p.name.endswith((".meta.jsonl", ".after.jsonl"))]

    if not args.no_analyze:
        for rname in run_names:
            try:
                a = analyze_recording(
                    root,
                    name=rname,
                    workers=args.workers,
                    sem_time_limit=args.sem_time_limit,
                    max_per_kernel=args.max_per_kernel,
                )
            except Exception as exc:
                a = {"run": rname, "error": f"analyze: {type(exc).__name__}: {exc}"[:2000]}
            rows.append(a)
            log_row(log_path, "analyze", a, 100000)

    return exit_status(rows, sum(r.get("bugs", 0) for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
