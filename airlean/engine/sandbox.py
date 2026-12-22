"""`analyze --untrusted`: analysing a recording from someone else.

A recording is a program. Its Metal source and metallibs go through Apple's toolchain, whose
LLVM-based tools are not hardened against crafted input ("a maliciously crafted ... bitcode
input file can cause arbitrary code to execute", https://llvm.org/docs/Security.html), and
stage A runs them on this Mac's GPU. With --untrusted (untrusted()):
  * the recording must pass the validator (airlean.record.validate) before anything else reads it;
  * every toolchain call of airlean.air.compile runs under `sandbox-exec` with a deny-default
    profile (profile()): it may run and read only the toolchain, the SDK, the system's own
    files and its input folder, write only its output folder, has no network and no IPC, and
    gets an empty environment. The llvmlite fallback, which parses bitcode in-process, is off;
  * a metallib is read only from the recording's own libs/ folder (library()); a path outside
    it is refused, so the recording cannot make AIRLean read a local file;
  * a source above MAX_SOURCE bytes or a metallib above MAX_LIBRARY bytes is refused, and a
    toolchain call is stopped after TIMEOUT seconds;
  * stage A does not run unless --allow-gpu (cli.pipeline_options): it runs the recorded code
    and launch sizes on the GPU, where a crafted kernel can hang or fault the GPU of the
    machine (and with it the display), not just the analysis. Its compiles of recorded source
    run in Metal's compiler service, which cannot read local files either (an `#include` of
    /etc/passwd or of a file in the home folder is "file not found" on macOS 27).
Refused code is not analysed: the coverage block counts it, and the report gives the reason.
The two environment variables carry the mode to the interpreter workers (spawned processes).
"""
from __future__ import annotations

import os
import resource
import shutil
import stat
import tempfile
from collections.abc import Callable, Iterable
from contextlib import contextmanager
from pathlib import Path

from airlean.errors import ToolError

LIBS_ENV = "AIRLEAN_UNTRUSTED"          # the recording's libs/ folder; set: --untrusted is on
SCRATCH_ENV = "AIRLEAN_UNTRUSTED_TMP"   # this run's scratch folder (compiles, module cache)
MAX_SOURCE = 4 << 20        # bytes of Metal source; the largest seen in real recordings is 55 KB
MAX_LIBRARY = 256 << 20     # bytes of a metallib; MLX's whole mlx.metallib is 214 MB
TIMEOUT = 120               # seconds per toolchain call (a 55 KB source compiles in under 1 s)
UNTRUSTED_CPU_LIMIT = 600   # seconds of CPU per untrusted Lean decider process
UNTRUSTED_FSIZE_LIMIT = 512 << 20   # max single file written by a child (512 MiB)
UNTRUSTED_AS_LIMIT = 16 << 30       # virtual address space cap for untrusted children (16 GiB)
SANDBOX_EXEC = "/usr/bin/sandbox-exec"
_SAFE_ENV_KEYS = ("PATH", "TMPDIR", "LANG", "LC_ALL", "LC_CTYPE")


def scrub_env(extra: dict[str, str] | None = None, *, allow_airlean: bool = True) -> dict[str, str]:
    """Build a minimal allowlisted environment for external/Lean subprocesses so host secrets
    (API keys, tokens, credentials) never leak into child processes."""
    env: dict[str, str] = {"PATH": "/usr/bin:/bin"}
    for k in _SAFE_ENV_KEYS:
        v = os.environ.get(k)
        if v is not None:
            env[k] = v
    if allow_airlean:
        for k, v in os.environ.items():
            if k.startswith("AIRLEAN_"):
                env[k] = v
    if extra:
        env.update(extra)
    return env


def rlimit_preexec(
    *,
    cpu_seconds: int | None = None,
    fsize_bytes: int | None = None,
    as_bytes: int | None = None,
    nproc: int | None = None,
) -> Callable[[], None]:
    """Return a subprocess `preexec_fn` that lowers POSIX resource limits (never raising if
    an OS kernel refuses a specific limit)."""
    limits = [
        (getattr(resource, "RLIMIT_CPU", None), cpu_seconds),
        (getattr(resource, "RLIMIT_FSIZE", None), fsize_bytes),
        (getattr(resource, "RLIMIT_AS", None), as_bytes),
        (getattr(resource, "RLIMIT_NPROC", None), nproc),
    ]

    def _apply() -> None:
        for lim, val in limits:
            if lim is None or val is None:
                continue
            try:
                soft, hard = resource.getrlimit(lim)
                nv = val if hard == resource.RLIM_INFINITY else min(val, hard)
                if soft != resource.RLIM_INFINITY:
                    nv = min(nv, soft)
                resource.setrlimit(lim, (nv, hard))
            except (OSError, ValueError):
                pass

    return _apply


def untrusted() -> bool:
    return bool(os.environ.get(LIBS_ENV))


def scratch() -> Path:
    return Path(os.environ[SCRATCH_ENV])


def library(path) -> Path:
    """`path` resolved (symbolic links followed), when it is a file in the recording's libs/
    folder of at most MAX_LIBRARY bytes; ValueError otherwise. A libs/ that is itself a link
    (to the home folder, say) is refused: it would widen the folder."""
    libs, p = Path(os.environ[LIBS_ENV]), Path(path).resolve()
    if libs.is_symlink():
        raise ValueError(f"{path}: the recording's libs/ folder is a symbolic link (refused with --untrusted)")
    if not p.is_relative_to(libs.resolve()):
        raise ValueError(f"{path} lies outside the recording's libs/ folder (refused with --untrusted)")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(p, flags)
    except OSError as exc:
        raise ValueError(f"{path} cannot be opened safely (refused with --untrusted): {exc}") from exc
    try:
        st = os.fstat(fd)
    finally:
        os.close(fd)
    if not stat.S_ISREG(st.st_mode):
        raise ValueError(f"{path} is not a regular file (refused with --untrusted)")
    if st.st_size > MAX_LIBRARY:
        raise ValueError(f"{path} has {st.st_size} bytes, above the --untrusted cap of {MAX_LIBRARY}")
    return p


def _quote(p: Path) -> str:
    return '"' + str(p).replace("\\", "\\\\").replace('"', '\\"') + '"'


def _ancestors(paths: Iterable[Path]) -> set:
    """Every folder above each path, as given and resolved (/var is /private/var): the tools
    look up the folders on the way to a file they may open."""
    out = set()
    for p in paths:
        for q in {Path(os.path.abspath(p)), Path(p).resolve()}:
            out.update(q.parents)
    return out


def profile(tools: Path, reads: Iterable[Path], writes: Iterable[Path]) -> str:
    """A deny-default sandbox profile: run programs under `tools`; read `tools`, `reads`,
    `writes` and the system's own files (/System, /usr but not /usr/local: libraries, the dyld
    cache); write `writes`. Nothing else: no network, no IPC, no home folder. Paths are folders."""
    reads, writes = [Path(p) for p in reads], [Path(p) for p in writes]
    mine = [tools, *reads, *writes]
    sub = lambda ps: " ".join(f"(subpath {_quote(Path(p).resolve())})" for p in ps)  # noqa: E731
    meta = " ".join(f"(literal {_quote(p)})" for p in sorted(_ancestors(mine)))
    return "\n".join([
        "(version 1)",
        "(deny default)",
        f"(allow process-exec {sub([tools])})",
        "(allow process-fork)",
        "(allow sysctl-read)",
        f"(allow file-read-metadata {meta})",
        f'(allow file-read* (literal "/") (subpath "/System") (subpath "/usr") '
        f'(literal "/dev/null") (literal "/dev/urandom") (literal "/dev/random") {sub(mine)})',
        f'(allow file-write* (literal "/dev/null") {sub(writes)})',
        '(deny file-read* (subpath "/usr/local"))',     # not the system's: Homebrew on Intel Macs
    ])


@contextmanager
def untrusted_run(rec: str):
    """Analyse recording `rec` in untrusted mode inside this block: refuse a recording the
    validator finds corrupt (ToolError, exit 4), then switch the mode on for this process and
    the workers it spawns, with a scratch folder that is deleted at the end."""
    from airlean.record.validate import validate
    if not Path(SANDBOX_EXEC).exists():
        raise ToolError(f"--untrusted needs {SANDBOX_EXEC}, which is missing")
    if Path(rec).is_symlink():
        raise ToolError(f"--untrusted: recording {rec} is a symbolic link (refused with --untrusted)")
    tmp = tempfile.mkdtemp(prefix="airlean-untrusted-")
    old = {k: os.environ.get(k) for k in (LIBS_ENV, SCRATCH_ENV)}
    os.environ[LIBS_ENV] = str(Path(os.path.abspath(rec)).parent / "libs")
    os.environ[SCRATCH_ENV] = tmp
    try:
        r = validate(rec)
        if r.n_problems:
            raise ToolError(f"--untrusted: {rec} is corrupt ({r.n_problems} problem(s); first: "
                            f"{r.problems[0]}); `airlean rec validate` lists them")
        yield
    finally:
        for k, v in old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(tmp, ignore_errors=True)
