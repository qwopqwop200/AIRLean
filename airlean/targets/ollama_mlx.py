"""Ollama MLX runner (`x/mlxrunner`) target driver.

Supports two ways to record and analyse Ollama's MLX runner and its custom Metal kernels:

1. **Go test binary mode (`--src OLLAMA_DIR`)**: compiles the `x/mlxrunner` Go test binary
   via `go test -c` (keeping the binary non-SIP) and records it directly under AIRLean.
2. **Runner binary mode (`--bin OLLAMA_OR_MLXRUNNER_BIN`)**: records an already-built
   `ollama` or `mlxrunner` binary (with optional `--resign-copy` when signed with the
   hardened runtime) with extra runner arguments after `--`.

By default, analysis focuses on `mlxrunner`'s own custom Metal kernels (runtime-compiled
`Dispatch.source` or non-`mlx.metallib` kernels) via `select_custom_kernels`; pass
`--all-kernels` to include MLX's standard library kernels as well.

Usage:
    python -m airlean.targets.ollama_mlx --src /path/to/ollama [--pkg ./x/mlxrunner/...]
    python -m airlean.targets.ollama_mlx --bin /path/to/mlxrunner [--resign-copy] -- -model ...
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

from ..paths import OUT
from .driver import exit_status, log_row, uniquify_kernel_names

DEFAULT_TAG = "ollama_mlx"
DEFAULT_PKG = "./x/mlxrunner/..."


def is_custom_mlxrunner_kernel(d) -> bool:
    """True when dispatch `d` is a custom kernel (runtime-compiled source or non-mlx metallib)."""
    if getattr(d, "source", None):
        return True
    lib = str(getattr(d, "library_path", "") or "")
    if lib and not lib.endswith("mlx.metallib") and not lib.startswith("/System/"):
        return True
    return False


def select_custom_kernels(dispatches: list, *, all_kernels: bool = False) -> list:
    """Select `mlxrunner`'s custom Metal kernels (or all dispatches when `all_kernels=True`)."""
    if all_kernels:
        return list(dispatches)
    custom = [d for d in dispatches if is_custom_mlxrunner_kernel(d)]
    return custom


def build_go_test_binary(
    ollama_src: str | Path,
    out_bin: Path,
    *,
    pkg: str = DEFAULT_PKG,
    tags: str = "",
    timeout: float = 600.0,
) -> Path:
    """Compile a Go test binary for `x/mlxrunner` via `go test -c -o OUT`."""
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["go", "test", "-c", "-o", str(out_bin)]
    if tags:
        cmd += ["-tags", tags]
    cmd.append(pkg)
    proc = subprocess.run(
        cmd,
        cwd=str(ollama_src),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"go test -c failed (rc={proc.returncode}): {proc.stderr[-800:]}")
    if not out_bin.is_file():
        raise FileNotFoundError(f"go test -c produced no binary at {out_bin}")
    return out_bin


def record_runner(
    binary: Path,
    root: Path,
    *,
    name: str = "mlxrunner",
    extra: list[str] | None = None,
    cwd: Path | None = None,
    resign_copy: bool = False,
    snapshot_max: int = 4 << 20,
    timeout: float = 600.0,
) -> dict:
    """Record a built `mlxrunner` binary (or Go test binary) under AIRLean."""
    from ..record.recorder import record

    if not binary.exists():
        raise FileNotFoundError(f"mlxrunner binary not found: {binary}")
    rec_path = root / "rec" / f"{name}.jsonl"
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    argv = [str(binary), *(extra or [])]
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
        resign_copy=resign_copy,
    )
    st = record.last_status
    (root / "rec" / f"{name}.stdout.txt").write_text(record.last_stdout, encoding="utf-8")
    (root / "rec" / f"{name}.stderr.txt").write_text(record.last_stderr, encoding="utf-8")
    custom = select_custom_kernels(ds, all_kernels=False)
    return {
        "run": name,
        "binary": str(binary),
        "dispatches": len(ds),
        "custom_dispatches": len(custom),
        "kernels": len({d.kernel for d in ds}),
        "custom_kernels": sorted({d.kernel for d in custom}),
        "program_ok": st.ok(),
        "program": st.describe(),
        "secs": time.time() - t0,
    }


def analyze_recording(
    root: Path,
    *,
    name: str = "mlxrunner",
    workers: int = 4,
    sem_time_limit: float = 60.0,
    max_per_kernel: int = 4,
    all_kernels: bool = False,
) -> dict:
    """Analyse recorded `mlxrunner` custom kernels through stages A and B."""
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
    pool = select_custom_kernels(ds, all_kernels=all_kernels) or ds
    sel = select_per_kernel(pool, max_per_kernel)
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
    ap = argparse.ArgumentParser(description="Record and analyse Ollama's MLX runner (`mlxrunner`).")
    ap.add_argument("--src", default="", help="Ollama source directory (compiles Go test binary with `go test -c`)")
    ap.add_argument("--bin", default="", help="built mlxrunner/ollama binary to record directly")
    ap.add_argument("--pkg", default=DEFAULT_PKG, help=f"Go package to compile with --src (default: {DEFAULT_PKG})")
    ap.add_argument("--tags", default="", help="optional Go build tags")
    ap.add_argument("--resign-copy", action="store_true",
                    help="record a temporary ad-hoc re-signed copy if the binary uses hardened runtime")
    ap.add_argument("--all-kernels", action="store_true",
                    help="analyse all MLX kernels in addition to mlxrunner's custom kernels")
    ap.add_argument("--tag", default=DEFAULT_TAG)
    ap.add_argument("--no-record", action="store_true")
    ap.add_argument("--no-analyze", action="store_true")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--sem-time-limit", type=float, default=60.0)
    ap.add_argument("--max-per-kernel", type=int, default=4)
    ap.add_argument("--snapshot-max", type=int, default=4 << 20)
    ap.add_argument("--timeout", type=float, default=600.0)
    ap.add_argument("extra", nargs=argparse.REMAINDER, help="extra arguments after -- passed to the runner binary")
    args = ap.parse_args(argv)

    extra = list(args.extra)
    if extra and extra[0] == "--":
        extra = extra[1:]

    root = OUT / "targets" / "ollama_mlx" / args.tag
    root.mkdir(parents=True, exist_ok=True)
    log_path = root / "driver.log"
    rows: list[dict] = []

    if not args.no_record:
        if not args.bin and not args.src:
            print("error: pass --src OLLAMA_DIR or --bin MLXRUNNER_BIN", file=sys.stderr)
            return 2
        try:
            exe = (
                Path(args.bin)
                if args.bin
                else build_go_test_binary(args.src, root / "bin" / "mlxrunner.test", pkg=args.pkg, tags=args.tags,
                                          timeout=args.timeout)
            )
            r = record_runner(
                exe,
                root,
                extra=extra,
                cwd=Path(args.src) if args.src else None,
                resign_copy=args.resign_copy,
                snapshot_max=args.snapshot_max,
                timeout=args.timeout,
            )
        except Exception as exc:
            r = {"run": "mlxrunner", "error": f"record: {type(exc).__name__}: {exc}"[:2000]}
        rows.append(r)
        log_row(log_path, "record", r, 100000)

    if not args.no_analyze:
        try:
            a = analyze_recording(
                root,
                workers=args.workers,
                sem_time_limit=args.sem_time_limit,
                max_per_kernel=args.max_per_kernel,
                all_kernels=args.all_kernels,
            )
        except Exception as exc:
            a = {"run": "mlxrunner", "error": f"analyze: {type(exc).__name__}: {exc}"[:2000]}
        rows.append(a)
        log_row(log_path, "analyze", a, 100000)

    return exit_status(rows, sum(r.get("bugs", 0) for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
