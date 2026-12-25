"""The Lean executables AIRLean runs (docs/lean.md, "Building").

    path(name)              where `lake build` puts it (via multicall `airlean-bin` / `airlean-test`)
    stale(name)             why it is not built from the current Lean sources ("" when it is)
    require(name, what)     its path; ToolError (exit 4) unless it is built and current
    run(name, requests)     its answer line to each request, from one process per executable
                            and arguments, kept for the rest of the run
    ask_json(name, what, requests)  require, then run with JSON requests and answers; a
                            failure is a ToolError
    disagree(msg, failures) Lean refutes what the interpreter found: raised under pytest, else
                            a tool failure (exit 4): appended to failures, or a ToolError

Lean decides every verdict it has an executable for; there is no Python fallback and no switch.
An executable that is not built or is stale stops the run (exit 4, naming `airlean setup
--lean`, which builds them all); `airlean doctor` lists them.

Freshness is lake's: `lake build --no-build HOST` (about 0.15 s) compares the content hashes of
every module the executable imports. Its yes is kept next to the executable (NAME.airlean),
under a hash of the content of every Lean source and lake file and the executable's size and
time, so later runs ask lake again only after a source changed.

An installed AIRLean (no source checkout) runs the executables its macOS arm64 wheel carries in
airlean/_lean/bin, built in CI from the Lean sources in airlean/_lean/src and linked against
the Lean toolchain's runtime and library in airlean/_lean/lib (scripts/build_wheel.py). Each
NAME.airlean holds the SHA-256 of those sources, the executable and the shared library;
an executable is current only when all three hashes match the installed files. There is no lake and no
fallback: a missing, stale or tampered one stops the run (exit 4).
"""
from __future__ import annotations

import atexit
import functools
import hashlib
import json
import os
import selectors
import shutil
import subprocess
import tempfile
import threading
import time
from pathlib import Path

from airlean.errors import ToolError
from airlean.paths import CHECKOUT, REPO

LEAN = REPO / "lean"
BIN = LEAN / ".lake" / "build" / "bin"
FIX = "airlean setup --lean"
BUNDLE = Path(__file__).resolve().parents[1] / "_lean"  # in the platform wheel only
SHARED = "libleanshared.dylib"                          # BUNDLE/lib: Lean's runtime and library
BUNDLED = not CHECKOUT
if BUNDLED:
    LEAN, BIN = BUNDLE / "src", BUNDLE / "bin"
    FIX = "pip install --force-reinstall airlean-*-macosx_15_0_arm64.whl"   # the wheel that carries them
LAKE_FILES = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")

# executable -> what it decides (airlean doctor; airlean setup --lean builds them all)
EXES = {
    "verdictcheck": "tier guards, preview gate, known-bug labels, stage A and D tiers",
    "coveragecheck": "the coverage block, --require-coverage, coverage --support",
    "hazardcheck": "inter-dispatch tiers and race pairs",
    "nancheck": "NaN origin, precision sites",
    "apicheck": "Metal API rules",
    "symbcheck": "stage C DEFINITE (--symbolic)",
    "fuzzcheck": "fuzz CONFIRMED",
    "overflowcheck": "32-bit index overflow (python -m airlean.checks.overflow)",
    "airlean-check": "airlean verify certificates",
    "monitorcheck": "stage B DEFINITE taint tiers (the taint monitor)",
    "leaneval": "stage B, stage D's reference run, the inter-dispatch access sets; the "
                "nan-origin --instr and --precision searches",
    "proveCheck": "airlean prove",
    "wavecheck": "Wave 1-9 compiled Lean decision, audit, reduction, and litmus RPCs",
    "reportcmd": "SARIF/JUnit/GitHub/Markdown/Xcode/HTML/TOML report formatters, OSV, diff, diagnostics",
    "enginecmd": "shard merge, TOML config parse/validate, sampling, findings grouping/fingerprinting",
    "reccmd": "recording-v2 validation, info/kernels/stream planning, deterministic redaction",
    "hazardextcmd": "trace extraction, Clang ABI parsing, standalone kernel auto-harness",
    "explainperfcmd": "CPU-IR normalization, explain causal slicing, advisory patch gen, perf diff",
    "utilcmd": "project init, kernel mutant generation/classification, cache keys, CLI formatting",
}

PROD_BIN = "airlean-bin"
TEST_BIN = "airlean-test"
_PROD_TOOLS = frozenset(EXES)
TEST_EXES = (
    "accesscheck", "evaltest", "memcheck", "recread", "intcheck",
    "boundsgen", "airparse", "grouptest", "floatcheck", "shadowcheck", "symbenum", "drtest",
    "native-suite",
)
_TEST_TOOLS = frozenset(TEST_EXES)


def host_bin(name: str) -> str:
    """Multicall binary name hosting `name` (`airlean-bin` for production tools, `airlean-test`
    for test-only helpers, or `name` itself for standalone/test binaries)."""
    if name in _PROD_TOOLS:
        return PROD_BIN
    if name in _TEST_TOOLS:
        return TEST_BIN
    return name


def shim_text(name: str) -> str:
    """Deterministic POSIX shell shim forwarding `BIN/<name>` to its multicall host binary."""
    host = host_bin(name)
    return f'#!/bin/sh\nexec "$(dirname "$0")/{host}" {name} "$@"\n'


def ensure_shims(bin_dir: Path | None = None, names=None) -> None:
    """Ensure tiny executable shims exist in `bin_dir` for multicall subcommands whose host
    binary is present (replaces any legacy standalone binaries and keeps `BIN/<name>` runnable)."""
    bdir = BIN if bin_dir is None else Path(bin_dir)
    want = (*_PROD_TOOLS, *_TEST_TOOLS) if names is None else tuple(names)
    for name in want:
        host = host_bin(name)
        if host == name or not (bdir / host).is_file():
            continue
        p = bdir / name
        text = shim_text(name)
        try:
            if p.is_file() and p.stat().st_size == len(text) and p.read_text(encoding="utf-8") == text:
                continue
        except (OSError, UnicodeDecodeError):
            pass
        tmp = p.with_name(f".{name}.{os.getpid()}.{threading.get_ident()}.shim")
        try:
            tmp.write_text(text, encoding="utf-8")
            tmp.chmod(0o755)
            tmp.replace(p)
        except OSError:
            try:
                tmp.unlink(missing_ok=True)
            except OSError:
                pass


def cmd(name: str, *args) -> tuple[str, ...]:
    """Direct argv invoking Lean tool `name` via its multicall host binary (zero shell hop)."""
    host = host_bin(name)
    if host != name:
        return (str(BIN / host), name, *map(str, args))
    return (str(BIN / name), *map(str, args))


class LeanError(RuntimeError):
    """A Lean executable failed: it crashed, timed out or answered the wrong number of lines.
    Each caller decides what that means for its stage (most: a tool failure, exit 4)."""


class LeanTimeout(LeanError):
    """A Lean executable gave no answer within its timeout."""


class Mismatch(AssertionError):
    """Lean refutes a finding of the interpreter (raised under pytest; an AssertionError, so
    that no `except ToolError` of a stage swallows it)."""


def strict() -> bool:
    """A disagreement raises (under pytest) instead of being a tool failure."""
    return "PYTEST_CURRENT_TEST" in os.environ


def disagree(msg: str, failures: list | None = None) -> None:
    """Lean refutes what the interpreter found: Mismatch under pytest, else a tool failure
    (exit 4): appended to failures (the run goes on), or without them a ToolError."""
    if strict():
        raise Mismatch(msg)
    if failures is None:
        raise ToolError(msg)
    failures.append(msg)


def path(name: str) -> Path:
    return BIN / name


def lake() -> str | None:
    elan_home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    p = shutil.which("lake") or str(elan_home / "bin" / "lake")
    return p if os.path.exists(p) else None


def _bundled_cadical() -> str:
    """Path to the wheel-bundled `cadical` binary if present, executable, and intact."""
    exe = BUNDLE / "bin" / "cadical"
    if not (exe.is_file() and os.access(exe, os.X_OK)):
        return ""
    stamp = BUNDLE / "bin" / "cadical.airlean"
    if stamp.is_file():
        try:
            want = stamp.read_text(encoding="utf-8").strip()
        except (OSError, UnicodeDecodeError):
            return ""
        if want and file_sha256(exe) != want:
            return ""
    return str(exe)


def _toolchain_cadical() -> str:
    """Resolve `cadical` directly from `~/.elan/toolchains/<toolchain>/bin/cadical` using
    `lean/lean-toolchain` (zero subprocesses, immune to concurrent `elan which` contention)."""
    tc_file = LEAN / "lean-toolchain"
    if not tc_file.is_file():
        return ""
    try:
        spec = tc_file.read_text(encoding="utf-8").strip()
    except OSError:
        return ""
    if not spec:
        return ""
    # elan toolchain directory naming: `/` -> `--`, `:` -> `---`
    dirname = spec.replace("/", "--").replace(":", "---")
    elan_home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    cand = elan_home / "toolchains" / dirname / "bin" / "cadical"
    if cand.is_file() and os.access(cand, os.X_OK):
        return str(cand)
    return ""


def cadical_info() -> tuple[str, str, str]:
    """Return `(path, source, sha256)` for CaDiCaL: checks bundled wheel binary first, then
    `AIRLEAN_CADICAL`, direct elan toolchain lookup, `elan which cadical`, then `cadical` on PATH."""
    if bundled := _bundled_cadical():
        return bundled, "bundled", file_sha256(Path(bundled))
    if env_p := os.environ.get("AIRLEAN_CADICAL"):
        ep = Path(env_p)
        if ep.is_file() and os.access(ep, os.X_OK):
            return str(ep), "env", file_sha256(ep)
    if tc_p := _toolchain_cadical():
        return tc_p, "elan", file_sha256(Path(tc_p))
    if LEAN.is_dir():
        elan_home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
        elan_bin = shutil.which("elan") or str(elan_home / "bin" / "elan")
        try:
            p = subprocess.run([elan_bin, "which", "cadical"], cwd=LEAN, capture_output=True,
                               text=True, check=True, timeout=60).stdout.strip()
            if p and Path(p).is_file():
                return p, "elan", file_sha256(Path(p))
        except (OSError, subprocess.SubprocessError):
            pass
    if on_path := shutil.which("cadical"):
        return on_path, "PATH", file_sha256(Path(on_path))
    return "", "missing", ""


@functools.cache
def cadical() -> str:
    """CaDiCaL executable (wheel-bundled, Lean toolchain via elan, or PATH; "" if unavailable).
    `symbcheck` and `proveCheck` always verify its LRAT proofs inside Lean."""
    return cadical_info()[0]


# --------------------------------------------------------------------------- freshness

# both for the rest of the process: a source edited during a run changes no executable
_hashes: dict = {}      # root -> sources_hash
_said: dict = {}        # (executable, size, time) -> stale() answer


def _sources(root: Path) -> list:
    out = [root / n for n in LAKE_FILES if (root / n).exists()]
    for d, dirs, files in os.walk(root):
        dirs[:] = sorted(x for x in dirs if not x.startswith("."))
        out += [Path(d) / f for f in sorted(files) if f.endswith(".lean")]
    return out


def files_hash(root: Path, files) -> str:
    """Hash of the paths (relative to root) and contents of files, in their order."""
    d = hashlib.sha256()
    for p in files:
        d.update(str(p.relative_to(root)).encode() + b"\0" + p.read_bytes() + b"\0")
    return d.hexdigest()


def sources_hash(root: Path | None = None) -> str:
    """Hash of the content of every Lean source and lake file under root (default lean/), once
    per process (about 7 ms)."""
    root = root or LEAN
    if root not in _hashes:
        _hashes[root] = files_hash(root, _sources(root))
    return _hashes[root]


def file_sha256(p: Path) -> str:
    """SHA-256 hex digest of file `p`, or '' if `p` cannot be read."""
    d = hashlib.sha256()
    try:
        with p.open("rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                d.update(chunk)
    except OSError:
        return ""
    return d.hexdigest()


def stale(name: str) -> str:
    """"" when `name` is built from the current Lean sources, else why not (once per process
    and build of the executable)."""
    if BUNDLED and not BIN.is_dir():
        return (
            f"no {name} (installed without bundled Lean executables — sdist or unsupported platform; "
            f"prebuilt wheels require macOS 15+ Apple silicon macosx_15_0_arm64, or clone the source "
            f"checkout and run `airlean setup --lean`)"
        )
    host = host_bin(name)
    exe = path(host)
    try:
        st = exe.stat()
    except OSError:
        return f"no {name}"
    memo = (host, exe, st.st_size, st.st_mtime_ns)
    if BUNDLED:
        stamp = exe.with_name(host + ".airlean")
        shared = exe.parent.parent / "lib" / SHARED
        if not shared.is_file():
            return f"{name} is missing its shared library {SHARED} ({shared})"
        try:
            st_stamp = stamp.stat()
            st_sh = shared.stat()
            bmemo = (host, exe, st.st_size, st.st_mtime_ns,
                     st_stamp.st_size, st_stamp.st_mtime_ns,
                     st_sh.st_size, st_sh.st_mtime_ns, sources_hash())
        except OSError:
            bmemo = None
        if bmemo is not None and bmemo in _said:
            ans = _said[bmemo]
        else:
            expected = bundle_stamp(exe)
            ans = "" if (expected and _read(stamp) == expected) else \
                "{name} is stale: not built from the installed Lean sources"
            if bmemo is not None:
                _said[bmemo] = ans
        return ans.format(name=name) if ans else ""
    if memo not in _said:
        _said[memo] = _stale(host, exe, f"{sources_hash()} {st.st_size} {st.st_mtime_ns}\n")
    ans = _said[memo]
    if not ans and host != name:
        ensure_shims(BIN, (name,))
    return ans.replace(f"{host} ", f"{name} ", 1) if ans else ""


def bundle_stamp(exe: Path) -> str:
    """What NAME.airlean next to a wheel's executable holds (scripts/build_wheel.py): the
    SHA-256 of the Lean sources, the executable itself and the shared library in ../lib."""
    exe_sha = file_sha256(exe)
    shared_sha = file_sha256(exe.parent.parent / "lib" / SHARED)
    if not exe_sha or not shared_sha:
        return ""
    return f"sha256 {sources_hash()} {exe_sha} {shared_sha}\n"


def _read(p: Path) -> str:
    try:
        return p.read_text()
    except OSError:
        return ""


def _stale(name: str, exe: Path, key: str) -> str:
    """stale(): the stamp next to the executable when it holds `key` (or a matching `sha256`
    content+binary stamp written by `stamp_prebuilt`), else lake (a yes is stamped)."""
    stamp = exe.with_name(name + ".airlean")
    saved = _read(stamp)
    if saved == key:
        return ""
    if saved.startswith("sha256 "):
        exe_sha = file_sha256(exe)
        if exe_sha and saved == f"sha256 {sources_hash()} {exe_sha}\n":
            return ""
    lk = lake()
    if lk is None:
        return f"{name} not checked against its sources (no `lake`)"
    try:
        r = subprocess.run([lk, "build", "--no-build", name], cwd=LEAN, capture_output=True, timeout=600)
    except (subprocess.TimeoutExpired, OSError) as exc:
        raise ToolError(f"{name}: `lake build --no-build` failed: {exc}") from exc
    if r.returncode:
        return f"{name} is stale"
    tmp = stamp.with_name(f"{stamp.name}.{os.getpid()}.{threading.get_ident()}")
    try:
        tmp.write_text(key)
        tmp.replace(stamp)
    except OSError:
        tmp.unlink(missing_ok=True)
    return ""


def stamp_prebuilt(targets=(PROD_BIN, TEST_BIN)) -> None:
    """Verify each built host binary with `lake build --no-build` and write a portable
    `sha256 <sources_hash> <exe_sha>` stamp next to it plus deterministic shims (used by CI to
    share prebuilt Lean binaries across macOS jobs without rebuilding or trusting mtimes)."""
    lk = lake()
    if lk is None:
        raise ToolError("`lake` not found; cannot stamp prebuilt Lean binaries")
    sh = sources_hash()
    for name in targets:
        host = host_bin(name)
        exe = path(host)
        if not exe.is_file():
            raise ToolError(f"{host}: missing executable at {exe}")
        r = subprocess.run([lk, "build", "--no-build", host], cwd=LEAN, capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            raise ToolError(f"{host}: `lake build --no-build` failed: {r.stderr or r.stdout}")
        exe_sha = file_sha256(exe)
        if not exe_sha:
            raise ToolError(f"{host}: cannot hash {exe}")
        stamp = exe.with_name(host + ".airlean")
        tmp = stamp.with_name(f"{stamp.name}.{os.getpid()}.{threading.get_ident()}")
        try:
            tmp.write_text(f"sha256 {sh} {exe_sha}\n", encoding="utf-8")
            tmp.replace(stamp)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    ensure_shims(BIN)


def require(name: str, what: str) -> Path:
    """The path of executable `name`, which `what` needs; ToolError (exit 4) unless it is built
    and current."""
    why = stale(name)
    if why:
        raise ToolError(f"{what} needs `lake exe {name}`: {why} (run `{FIX}`)")
    return path(name)


def build(targets=("AIRLean", *EXES), **kw) -> subprocess.CompletedProcess:
    """`lake build` of the proofs and every executable (`airlean setup --lean`); maps multicall
    subcommand names to their host binary (`airlean-bin` / `airlean-test`) and refreshes shims."""
    lk = lake()
    if lk is None:
        raise ToolError("`lake` not found; install elan: https://github.com/leanprover/elan")
    mapped: list[str] = []
    for t in targets:
        ht = host_bin(t)
        if ht not in mapped:
            mapped.append(ht)
    r = subprocess.run([lk, "build", *mapped], cwd=LEAN, **kw)
    if r.returncode == 0:
        shim_names = []
        if PROD_BIN in mapped:
            shim_names.extend(_PROD_TOOLS)
        if TEST_BIN in mapped:
            shim_names.extend(_TEST_TOOLS)
        if shim_names:
            ensure_shims(BIN, shim_names)
    return r


# --------------------------------------------------------------------------- running

def _scrub_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("DYLD_", "MTLREC_")) or k == "AIRLEAN_SEAL_LOG"}
    if extra:
        env.update(extra)
    return env


def _is_untrusted() -> bool:
    return os.environ.get("AIRLEAN_UNTRUSTED", "").strip().lower() in ("1", "true", "yes")


class _Proc:
    """A running executable that answers each request with one line."""

    def __init__(self, argv: tuple, *, untrusted: bool = False):
        self.err = tempfile.TemporaryFile()
        env = _scrub_env({"LEAN_ABORT_ON_PANIC": "1"})
        preexec = None
        if untrusted:
            import resource
            def _apply_rlimits() -> None:
                resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
                resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 30, 1 << 30))
            preexec = _apply_rlimits
        self.p = None
        self.closed = False
        try:
            self.p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      stderr=self.err, bufsize=0, env=env, preexec_fn=preexec)
            os.set_blocking(self.p.stdin.fileno(), False)
        except BaseException:
            if self.p is not None:
                self.close()
            else:
                self.closed = True
                self.err.close()
            raise
        self.pid = os.getpid()
        self.lock = threading.Lock()

    def ask(self, data: bytes, n: int, timeout: float | None) -> list:
        fin, fout = self.p.stdin.fileno(), self.p.stdout.fileno()
        sel = selectors.DefaultSelector()
        sel.register(fout, selectors.EVENT_READ)
        if data:
            sel.register(fin, selectors.EVENT_WRITE)
        todo, chunks, lines = memoryview(data), [], 0
        end = None if timeout is None else time.monotonic() + timeout
        try:
            while lines < n:
                left = None if end is None else end - time.monotonic()
                if left is not None and left <= 0:
                    raise LeanTimeout(f"no answer in {timeout:.0f} s")
                for key, _ in sel.select(left):
                    if key.fd == fin:
                        try:
                            todo = todo[os.write(fin, todo[:1 << 16]):]
                        except BlockingIOError:
                            continue
                        except BrokenPipeError:
                            todo = todo[:0]
                        if not todo:
                            sel.unregister(fin)
                    else:
                        c = os.read(fout, 1 << 16)
                        if not c:
                            wait_t = 5.0 if left is None else min(5.0, max(0.1, left))
                            try:
                                rc = self.p.wait(timeout=wait_t)
                            except subprocess.TimeoutExpired:
                                try:
                                    self.p.kill()
                                except OSError:
                                    pass
                                try:
                                    self.p.wait(timeout=5)
                                except (OSError, subprocess.TimeoutExpired):
                                    pass
                                raise LeanError(f"closed stdout without exiting: {self.stderr()}") from None
                            raise LeanError(f"exit {rc}: {self.stderr()}")
                        chunks.append(c)
                        lines += c.count(b"\n")
        finally:
            sel.close()
        out = b"".join(chunks).decode(errors="replace").split("\n")
        if lines != n or out[-1]:
            raise LeanError(f"{lines} answer lines to {n} requests")
        return out[:-1]

    def stderr(self) -> str:
        self.err.seek(0)
        return self.err.read().decode(errors="replace").strip()[-300:]

    def close(self):
        if self.closed:
            return
        self.closed = True
        try:
            self.p.stdin.close()
            self.p.wait(timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            try:
                self.p.kill()
            except OSError:
                pass
            try:
                self.p.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
                pass
        if self.p.stdout is not None:
            try:
                self.p.stdout.close()
            except OSError:
                pass
        self.err.close()


_procs: dict = {}       # (argv, seal_log) -> _Proc
_procs_lock = threading.Lock()
_close_hooks: list = []  # callbacks fn(seal_log: str | None) for non-_Proc Lean processes (e.g. leaneval)


def register_close_hook(fn) -> None:
    """Register a cleanup callback invoked by `close_seal(seal_log)` and `stop_all()` (with None)."""
    with _procs_lock:
        if fn not in _close_hooks:
            _close_hooks.append(fn)


def run(exe: str | Path, requests: list, args=(), timeout: float | None = 3600) -> list:
    """The answer line of executable `exe` (a name, or a path) to each request (a text of one
    or more lines that it answers with one line), from one process per executable and arguments
    that stays for the rest of the run. LeanError when it fails or gives no answer within
    timeout seconds (None: no limit); the process is then stopped."""
    if not requests:
        return []
    if isinstance(exe, str):
        label = exe
        exe_p = require(exe, f"`{exe}`") if exe in EXES else path(exe)
        argv = cmd(exe, *args) if host_bin(exe) != exe else (str(exe_p), *map(str, args))
    else:
        exe_p = Path(exe)
        label = exe_p.name
        if exe_p.name in EXES and exe_p == path(exe_p.name):
            require(exe_p.name, f"`{exe_p.name}`")
        if exe_p.parent == BIN and host_bin(exe_p.name) != exe_p.name:
            argv = cmd(exe_p.name, *args)
        else:
            argv = (str(exe_p), *map(str, args))
    untrusted = _is_untrusted()
    if untrusted:
        timeout = 120 if timeout is None else min(timeout, 120)
    key = (argv, os.environ.get("AIRLEAN_SEAL_LOG", ""), untrusted)
    data = "".join(r if r.endswith("\n") else r + "\n" for r in requests).encode()
    while True:
        dead: _Proc | None = None
        fresh = False
        try:
            with _procs_lock:
                p = _procs.get(key)
                if p is None or p.pid != os.getpid() or p.closed or p.p.poll() is not None:
                    if p is not None and p.pid == os.getpid() and not p.closed:
                        dead = p
                        del _procs[key]
                    p = _procs[key] = _Proc(argv, untrusted=untrusted)
                    fresh = True
        finally:
            if dead is not None:
                _close_proc(dead)
        with p.lock:
            if p.closed or (not fresh and p.p.poll() is not None):
                with _procs_lock:
                    if _procs.get(key) is p:
                        del _procs[key]
                p.close()
                continue
            try:
                return p.ask(data, len(requests), timeout)
            except LeanError as e:
                _stop(key, p)
                raise type(e)(f"{label}: {e}") from None
            except BaseException:
                _stop(key, p)
                raise


def _close_proc(p: _Proc) -> None:
    """Close `p` under `p.lock`; if a thread is blocked inside `p.ask()`, kill `p.p` first so
    its `select()` wakes immediately instead of blocking shutdown."""
    if p.lock.acquire(blocking=False):
        try:
            p.close()
        finally:
            p.lock.release()
        return
    try:
        p.p.kill()
    except OSError:
        pass
    with p.lock:
        p.close()


def close_seal(seal_log: str) -> None:
    """Close persistent Lean processes spawned for `seal_log` when its session ends."""
    with _procs_lock:
        keys = [k for k, p in _procs.items() if k[1] == seal_log and p.pid == os.getpid()]
        mine = [_procs.pop(k) for k in keys]
        hooks = list(_close_hooks)
    for p in mine:
        _close_proc(p)
    for fn in hooks:
        fn(seal_log)


def ask_json(name: str, what: str, requests: list, timeout: float | None = 3600) -> list:
    """The JSON answer of executable `name`, which `what` needs, to each request (a JSON value);
    ToolError (exit 4) when it is not built and current, fails, or answers what is not JSON."""
    require(name, what)
    try:
        return [json.loads(x) for x in run(name, [json.dumps(r) for r in requests], timeout=timeout)]
    except (OSError, LeanError, ValueError) as e:
        raise ToolError(f"{name} failed ({type(e).__name__}: {e})") from None


def _stop(argv, p):
    with _procs_lock:
        if _procs.get(argv) is p:
            del _procs[argv]
    try:
        p.p.kill()
    except OSError:
        pass
    finally:
        p.close()


@atexit.register
def stop_all() -> None:
    """End every process this Python process started (their stdin closes: they exit)."""
    with _procs_lock:
        mine = [p for p in _procs.values() if p.pid == os.getpid()]
        _procs.clear()
        hooks = list(_close_hooks)
    for p in mine:
        _close_proc(p)
    for fn in hooks:
        fn(None)
