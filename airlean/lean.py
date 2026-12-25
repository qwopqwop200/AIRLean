"""Compiled Lean binary locator, output paths, SHA-256 freshness verifier, and one-shot JSON runner."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

from airlean.errors import ToolError

REPO = Path(__file__).resolve().parents[1]
CHECKOUT = (REPO / "pyproject.toml").is_file() and (REPO / "lean" / "lakefile.toml").is_file()
PROD_BIN, TEST_BIN, SHARED = "airlean-bin", "airlean-test", "libleanshared.dylib"
LAKE_FILES = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
PROD_SUBCMDS = (
    "verdictcheck", "coveragecheck", "hazardcheck", "nancheck", "apicheck", "symbcheck",
    "fuzzcheck", "overflowcheck", "airlean-check", "monitorcheck", "leaneval", "proveCheck",
    "metallibparse", "wavecheck", "reportcmd", "enginecmd", "reccmd", "hazardextcmd",
    "explainperfcmd", "utilcmd", "nativecli", "cli",
)
TEST_SUBCMDS = (
    "accesscheck", "evaltest", "memcheck", "recread", "intcheck", "boundsgen", "airparse",
    "grouptest", "floatcheck", "shadowcheck", "symbenum", "drtest", "native-suite",
)
EXES = PROD_SUBCMDS
_BUNDLED = REPO / "airlean" / "_lean"
LEAN = (REPO / "lean") if CHECKOUT else (_BUNDLED / "src")
BIN = (LEAN / ".lake" / "build" / "bin") if CHECKOUT else (_BUNDLED / "bin")


def _default_out() -> Path:
    if env := os.environ.get("AIRLEAN_OUT"):
        return Path(env).expanduser().resolve()
    return (REPO / "out" if CHECKOUT else Path.home() / "Library" / "Caches" / "airlean").resolve()


RECORDER_DIR = _default_out() / "cache" / "record"


def recordings(*parts: str) -> Path:
    return (_default_out() / "recordings").joinpath(*parts)


def host_bin(name: str) -> str:
    if name in (PROD_BIN, TEST_BIN):
        return name
    if name in TEST_SUBCMDS:
        return TEST_BIN
    if name in PROD_SUBCMDS:
        return PROD_BIN
    raise ValueError(f"unknown Lean executable or subcommand: {name!r}")


def path(name: str) -> Path:
    return BIN / name


def cmd(name: str, *args: str) -> tuple[str, ...]:
    h = host_bin(name)
    return (str(BIN / h), *args) if h == name else (str(BIN / h), name, *args)


def file_sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def _sources(lean_dir: Path = LEAN) -> list[Path]:
    files = [lean_dir / f for f in LAKE_FILES if (lean_dir / f).is_file()]
    for sub in ("AIRLean.lean", "AirleanBin.lean", "AirleanTest.lean", "AIRLean", "Cmd", "CmdTest"):
        p = lean_dir / sub
        files.extend(sorted(p.rglob("*.lean")) if p.is_dir() else ([p] if p.is_file() else []))
    return sorted(set(files))


def sources_hash(lean_dir: Path = LEAN) -> str:
    h = hashlib.sha256()
    for p in _sources(lean_dir):
        h.update(f"{p.relative_to(lean_dir).as_posix()}\0{file_sha256(p)}\n".encode())
    return h.hexdigest()


def bundle_stamp(exe_path: Path) -> str:
    parts = [f"src:{sources_hash()}", f"bin:{file_sha256(exe_path)}"]
    if (shared := exe_path.parent.parent / "lib" / SHARED).is_file():
        parts.append(f"lib:{file_sha256(shared)}")
    return "\n".join(parts) + "\n"


def stamp_prebuilt(bin_dir: Path = BIN) -> None:
    for host in (PROD_BIN, TEST_BIN):
        if (p := bin_dir / host).is_file():
            (bin_dir / f"{host}.airlean").write_text(bundle_stamp(p), encoding="utf-8")


def ensure_shims(bin_dir: Path = BIN, names: tuple[str, ...] = EXES) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    for name in names:
        h = host_bin(name)
        if h == name or not (bin_dir / h).is_file():
            continue
        shim, body = bin_dir / name, f'#!/bin/sh\nexec "$(dirname "$0")/{h}" {name} "$@"\n'
        if not shim.is_file() or shim.read_text(encoding="utf-8", errors="replace") != body:
            shim.write_text(body, encoding="utf-8")
            shim.chmod(0o755)


def stale(name: str) -> str:
    h = host_bin(name)
    exe_p = BIN / h
    if not exe_p.is_file() or not os.access(exe_p, os.X_OK):
        return f"no {h}"
    stamp_p = BIN / f"{h}.airlean"
    if not stamp_p.is_file():
        return f"{h} not stamped (run `airlean setup --lean`)"
    try:
        return "" if stamp_p.read_text(encoding="utf-8") == bundle_stamp(exe_p) else f"{h} is stale"
    except (OSError, UnicodeDecodeError):
        return f"{h} stamp unreadable"


def require(name: str, what: str) -> Path:
    if why := stale(name):
        raise ToolError(f"{what} needs `lake exe {name}`: {why} (run `airlean setup --lean`)")
    return path(name)


def build(names: tuple[str, ...] = (PROD_BIN, TEST_BIN)) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, "PATH": f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin:{os.environ.get('PATH', '')}"}
    r = subprocess.run(["lake", "build", *sorted({host_bin(n) for n in names})], cwd=LEAN, env=env, capture_output=True, text=True)
    if r.returncode == 0:
        stamp_prebuilt()
        ensure_shims()
    return r


def cadical() -> str | None:
    bundled = BIN / "cadical"
    return str(bundled) if bundled.is_file() and os.access(bundled, os.X_OK) else shutil.which("cadical")


def ask_json(exe_name: str, what: str, requests: list[dict[str, Any]], *, timeout: float = 120.0) -> list[dict[str, Any]]:
    if not requests:
        return []
    require(exe_name, what)
    payload = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in requests)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))} | {"LEAN_ABORT_ON_PANIC": "1"}
    try:
        proc = subprocess.run(cmd(exe_name), input=payload, capture_output=True, text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired as exc:
        raise ToolError(f"{exe_name} timed out after {timeout}s") from exc
    if proc.returncode != 0:
        raise ToolError(f"{exe_name} failed (exit {proc.returncode}): {proc.stderr[-500:]}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(requests):
        raise ToolError(f"{exe_name} returned {len(lines)} lines for {len(requests)} requests")
    return [json.loads(ln) for ln in lines]
