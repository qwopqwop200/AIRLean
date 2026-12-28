"""Compiled Lean binary locator, output paths, SHA-256 freshness verifier, and one-shot JSON runner."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from contextlib import suppress
from pathlib import Path
from typing import Any

from airlean.errors import ToolError

REPO = Path(__file__).resolve().parents[1]
CHECKOUT = (REPO / "pyproject.toml").is_file() and (REPO / "lean" / "lakefile.toml").is_file()
PROD_BIN, TEST_BIN, SHARED = "airlean-bin", "airlean-test", "libleanshared.dylib"
LAKE_FILES = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
PROD_SUBCMDS = (
    "verdictcheck", "coveragecheck", "hazardcheck", "nancheck", "apicheck", "symbcheck",
    "fuzzcheck", "overflowcheck", "airlean-check", "monitorcheck", "leaneval",
    "metallibparse", "reportcmd", "enginecmd", "reccmd", "hazardextcmd",
    "explainperfcmd", "utilcmd", "nativecli", "cli",
)
TEST_SUBCMDS = (
    "accesscheck", "evaltest", "memcheck", "recread", "intcheck", "boundsgen", "airparse",
    "grouptest", "floatcheck", "shadowcheck", "symbenum", "drtest", "native-suite",
)
EXES = PROD_SUBCMDS
ALL_SUBCMDS = (*PROD_SUBCMDS, *TEST_SUBCMDS)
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


def stamp_prebuilt(bin_dir: Path = BIN, hosts: tuple[str, ...] = (PROD_BIN, TEST_BIN)) -> None:
    for host in hosts:
        if (p := bin_dir / host).is_file():
            (bin_dir / f"{host}.airlean").write_text(bundle_stamp(p), encoding="utf-8")


def ensure_shims(bin_dir: Path = BIN, names: tuple[str, ...] = ALL_SUBCMDS) -> None:
    bin_dir.mkdir(parents=True, exist_ok=True)
    for name in names:
        h = host_bin(name)
        if h == name or not (bin_dir / h).is_file():
            continue
        shim, body = bin_dir / name, f'#!/bin/sh\nexec "$(dirname "$0")/{h}" {name} "$@"\n'
        if not shim.is_file() or shim.read_text(encoding="utf-8", errors="replace") != body:
            shim.write_text(body, encoding="utf-8")
        if not os.access(shim, os.X_OK):
            shim.chmod(0o755)
    valid = set(ALL_SUBCMDS)
    for entry in bin_dir.iterdir():
        if entry.name in valid or entry.name in (PROD_BIN, TEST_BIN) or not entry.is_file() or entry.is_symlink():
            continue
        with suppress(OSError):
            if entry.stat().st_size > 256:
                continue
            txt = entry.read_text(encoding="utf-8", errors="replace")
            if any(txt == f'#!/bin/sh\nexec "$(dirname "$0")/{h}" {entry.name} "$@"\n' for h in (PROD_BIN, TEST_BIN)):
                entry.unlink(missing_ok=True)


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
    p = path(name)
    if host_bin(name) != name and (not p.is_file() or not os.access(p, os.X_OK)):
        raise ToolError(f"{what} needs shim {p} (run `airlean setup --lean`)")
    return p


def _metal_host_stamp(src: Path, dst: Path) -> str:
    return f"src:{file_sha256(src)}\nbin:{file_sha256(dst)}\n"


def build_metal_host() -> subprocess.CompletedProcess[str] | None:
    """Compile and SHA-256 stamp `out/bin/airlean-metal-host` from `lean/ffi/metal_host.m` on macOS."""
    if not CHECKOUT or sys.platform != "darwin":
        return None
    src = LEAN / "ffi" / "metal_host.m"
    if not src.is_file() or shutil.which("clang") is None:
        return None
    dst = _default_out() / "bin" / "airlean-metal-host"
    stamp = dst.with_name("airlean-metal-host.airlean")
    if _is_exec(dst) and stamp.is_file():
        with suppress(OSError, UnicodeDecodeError):
            if stamp.read_text(encoding="utf-8") == _metal_host_stamp(src, dst):
                return subprocess.CompletedProcess([], 0, "", "")
    dst.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{dst.name}.", suffix=".tmp", dir=dst.parent)
    os.close(fd)
    tmp = Path(tmp_name)
    try:
        r = subprocess.run(
            [
                "clang", "-fobjc-arc", "-O2", "-Wall", "-Wextra", "-Werror",
                "-framework", "Foundation", "-framework", "Metal", str(src), "-o", str(tmp),
            ],
            cwd=REPO, capture_output=True, text=True,
        )
        if r.returncode == 0:
            tmp.replace(dst)
            stamp.write_text(_metal_host_stamp(src, dst), encoding="utf-8")
        return r
    finally:
        with suppress(OSError):
            tmp.unlink()


def build(names: tuple[str, ...] = (PROD_BIN, TEST_BIN)) -> subprocess.CompletedProcess[str]:
    if not CHECKOUT:
        raise ToolError("cannot run `lake build` outside a source checkout")
    hosts = tuple(sorted({host_bin(n) for n in names}))
    if not hosts:
        raise ValueError("build() requires at least one Lean target")
    env = {**os.environ, "PATH": f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin:{os.environ.get('PATH', '')}"}
    r = subprocess.run(["lake", "build", *hosts], cwd=LEAN, env=env, capture_output=True, text=True)
    if r.returncode == 0:
        stamp_prebuilt(hosts=hosts)
        ensure_shims(names=tuple(n for n in ALL_SUBCMDS if host_bin(n) in hosts))
        mh = build_metal_host()
        if mh is not None and mh.returncode != 0:
            return mh
    return r


def _is_exec(p: Path) -> bool:
    return p.is_file() and os.access(p, os.X_OK)


def cadical() -> str | None:
    if (env_cad := os.environ.get("AIRLEAN_CADICAL")) and _is_exec(p := Path(env_cad).expanduser()):
        return str(p)
    bundled, stamp = BIN / "cadical", BIN / "cadical.airlean"
    if _is_exec(bundled):
        if not stamp.is_file():
            return str(bundled)
        with suppress(OSError, UnicodeDecodeError):
            if stamp.read_text(encoding="utf-8").strip() == file_sha256(bundled):
                return str(bundled)
    elan_home = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan")).expanduser()
    cands = [Path(s).expanduser() / "bin" / "cadical"] if (s := os.environ.get("LEAN_SYSROOT")) else []
    with suppress(OSError, UnicodeDecodeError):
        if (tc := LEAN / "lean-toolchain").is_file():
            if spec := tc.read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---"):
                cands.append(elan_home / "toolchains" / spec / "bin" / "cadical")
    if (hit := next((str(p) for p in cands if _is_exec(p)), None)) is not None:
        return hit
    elan_bin = shutil.which("elan") or (str(p) if _is_exec(p := elan_home / "bin" / "elan") else None)
    if elan_bin and LEAN.is_dir():
        with suppress(OSError, subprocess.SubprocessError):
            r = subprocess.run([elan_bin, "which", "cadical"], cwd=LEAN, capture_output=True, text=True, timeout=10)
            if r.returncode == 0 and (cand := r.stdout.strip()) and _is_exec(Path(cand)):
                return cand
    return shutil.which("cadical")


def ask_json(exe_name: str, what: str, requests: list[dict[str, Any]], *, timeout: float = 120.0) -> list[dict[str, Any]]:
    if not requests:
        return []
    if why := stale(exe_name):
        raise ToolError(f"{what} needs `lake exe {exe_name}`: {why} (run `airlean setup --lean`)")
    payload = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in requests)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))} | {"LEAN_ABORT_ON_PANIC": "1"}
    try:
        proc = subprocess.run(cmd(exe_name), input=payload.encode(), capture_output=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired as exc:
        raise ToolError(f"{exe_name} timed out after {timeout}s") from exc
    except OSError as exc:
        raise ToolError(f"failed to run {exe_name}: {exc}") from exc
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace")[-500:]
        raise ToolError(f"{exe_name} failed (exit {proc.returncode}): {err}")
    try:
        lines = [ln for ln in proc.stdout.decode("utf-8").split("\n") if ln.strip()]
    except UnicodeDecodeError as exc:
        raise ToolError(f"{exe_name} returned invalid UTF-8: {exc}") from exc
    if len(lines) != len(requests):
        raise ToolError(f"{exe_name} returned {len(lines)} lines for {len(requests)} requests")
    try:
        return [json.loads(ln) for ln in lines]
    except json.JSONDecodeError as exc:
        raise ToolError(f"{exe_name} returned invalid JSON: {exc}") from exc
