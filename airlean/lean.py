"""Compiled Lean binary locator, output/cache paths, SHA-256 freshness verifier, and one-shot runner."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

from airlean.errors import ToolError

_PKG = Path(__file__).resolve().parent
REPO = _PKG.parent
CHECKOUT = (REPO / "pyproject.toml").is_file() and (REPO / "lean" / "lakefile.toml").is_file()


def _default_out() -> Path:
    if env := os.environ.get("AIRLEAN_OUT"):
        return Path(env).expanduser().resolve()
    if CHECKOUT:
        return (REPO / "out").resolve()
    return (Path.home() / "Library" / "Caches" / "airlean").resolve()


OUT = _default_out()
CACHE = OUT / "cache"
RECORDINGS = OUT / "recordings"
RECORDER_DIR = CACHE / "record"


def recordings(*parts: str) -> Path:
    return (_default_out() / "recordings").joinpath(*parts)


def cache(*parts: str) -> Path:
    return (_default_out() / "cache").joinpath(*parts)

PROD_BIN = "airlean-bin"
TEST_BIN = "airlean-test"
SHARED = "libleanshared.dylib"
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


class LeanError(RuntimeError):
    pass


class LeanTimeout(LeanError):
    pass


class Mismatch(AssertionError):
    pass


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
    out = [lean_dir / f for f in LAKE_FILES if (lean_dir / f).is_file()]
    for sub in ("AIRLean.lean", "AirleanBin.lean", "AirleanTest.lean", "AIRLean", "Cmd", "CmdTest"):
        p = lean_dir / sub
        if p.is_file():
            out.append(p)
        elif p.is_dir():
            out.extend(sorted(p.rglob("*.lean")))
    return sorted(set(out))


def files_hash(root: Path, files: list[Path]) -> str:
    h = hashlib.sha256()
    for p in files:
        h.update(p.relative_to(root).as_posix().encode())
        h.update(b"\0")
        h.update(file_sha256(p).encode())
        h.update(b"\n")
    return h.hexdigest()


def sources_hash(lean_dir: Path = LEAN) -> str:
    return files_hash(lean_dir, _sources(lean_dir))


def bundle_stamp(exe_path: Path) -> str:
    parts = [f"src:{sources_hash()}", f"bin:{file_sha256(exe_path)}"]
    shared = exe_path.parent.parent / "lib" / SHARED
    if shared.is_file():
        parts.append(f"lib:{file_sha256(shared)}")
    return "\n".join(parts) + "\n"


def stamp_prebuilt(bin_dir: Path = BIN) -> None:
    for host in (PROD_BIN, TEST_BIN):
        p = bin_dir / host
        if p.is_file():
            (bin_dir / f"{host}.airlean").write_text(bundle_stamp(p), encoding="utf-8")


def ensure_shims(bin_dir: Path = BIN, names: tuple[str, ...] = EXES) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    for name in names:
        h = host_bin(name)
        if h == name or not (bin_dir / h).is_file():
            continue
        shim = bin_dir / name
        body = f'#!/bin/sh\nexec "$(dirname "$0")/{h}" {name} "$@"\n'
        if not shim.is_file() or shim.read_text(encoding="utf-8", errors="replace") != body:
            shim.write_text(body, encoding="utf-8")
            shim.chmod(0o755)


def stale(name: str) -> str:
    h = host_bin(name)
    exe_p = BIN / h
    if not exe_p.is_file() or not os.access(exe_p, os.X_OK):
        return f"no {h}"
    stamp_p = BIN / f"{h}.airlean"
    if stamp_p.is_file():
        try:
            current = stamp_p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            return f"{h} stamp unreadable"
        return "" if current == bundle_stamp(exe_p) else f"{h} is stale"
    return f"{h} not stamped (run `airlean setup --lean`)"


def require(name: str, what: str) -> Path:
    if why := stale(name):
        raise ToolError(f"{what} needs `lake exe {name}`: {why} (run `airlean setup --lean`)")
    return path(name)


def build(names: tuple[str, ...] = (PROD_BIN, TEST_BIN)) -> subprocess.CompletedProcess[str]:
    hosts = sorted({host_bin(n) for n in names})
    env = dict(os.environ)
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin:{env.get('PATH', '')}"
    r = subprocess.run(["lake", "build", *hosts], cwd=LEAN, env=env, capture_output=True, text=True)
    if r.returncode == 0:
        stamp_prebuilt()
        ensure_shims()
    return r


def cadical() -> str | None:
    bundled = BIN / "cadical"
    if bundled.is_file() and os.access(bundled, os.X_OK):
        return str(bundled)
    return shutil.which("cadical")


def ask_json(exe_name: str, what: str, requests: list[dict[str, Any]], *, timeout: float = 120.0) -> list[dict[str, Any]]:
    if not requests:
        return []
    require(exe_name, what)
    payload = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in requests)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))}
    env["LEAN_ABORT_ON_PANIC"] = "1"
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


def stop_all() -> None:
    pass
