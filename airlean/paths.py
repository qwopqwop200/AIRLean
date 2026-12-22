"""Where AIRLean keeps its files.

Everything lives under one output root, ``OUT``:

* ``out/`` of the source checkout when airlean runs from a checkout (editable install), or
* ``~/.cache/airlean`` for a regular (non-editable) install,
* or whatever ``AIRLEAN_OUT`` names.

Layout (see docs/usage.md, "Output directory"):

    out/recordings/   raw dispatch recordings (JSONL + .meta.jsonl + libs/).  Large (a library
                      test file can produce tens of GB) and disposable: re-record at will.
        check/        `airlean check` recordings (deleted after the analysis unless --keep)
        suite/<lib>/  `airlean dev suite record`
        regress/<lib>/  `airlean dev regress`
        fuzzsan/<lib>-<ver>/  `airlean dev fuzzsan`
        upstream/     `airlean dev upstream-check`
        env/          `airlean env` (without --out)
        api/ pytest/  airlean.check / capture and the pytest plugin (deleted after the analysis)
    out/cache/        derived data that can always be rebuilt
        air/mlx-<version>/ll   textual AIR of every MLX kernel (`airlean setup --mlx-air`)
        record/       the recorder dylib
        gpu/          assembled .metallib files, GPU-runner scratch
        compile/ jit/ metallib_ll/ air_index/   compiler and parser caches
        results/      per-launch analysis results (airlean.engine.cache)
        prove_lrat/   untrusted LRAT slice proof cache for `airlean prove` (always re-checked by Lean)
    out/results/      findings JSONL, reports, fuzzer summaries and repro scripts (small; keep)
        suite/ regress/ fuzz/ fuzzsan/ upstream/
    out/venvs/        extra interpreters (other library versions); never touched by `clean`.
                      In a git worktree this is the main checkout's out/venvs ($AIRLEAN_VENVS)
        hunt/         `airlean dev hunt fetch`: one immutable venv per library build

`airlean clean` deletes recordings / cache (never results unless asked). The rebuildable
caches are kept under a size cap by deleting the least recently used files (``trim_cache``).
Older checkouts wrote AIR to out/air/, recordings to out/suite/, out/regress/, ...; readers
fall back to those legacy locations (``legacy_*`` below) so existing data keeps working.
"""
from __future__ import annotations

import os
import time
from pathlib import Path

__all__ = [
    "CACHE",
    "CACHE_MAX_ENV",
    "CACHE_MAX_GB",
    "CHECKOUT",
    "EVICTABLE",
    "GPU_CACHE",
    "GPU_TMP",
    "MAIN",
    "OUT",
    "RECORDER_DIR",
    "RECORDINGS",
    "REPO",
    "RESULTS",
    "VENVS",
    "cache",
    "cache_cap",
    "corpus",
    "find_recording",
    "ggml_src",
    "mlx_air_dir",
    "mlx_air_root",
    "recordings",
    "require_checkout",
    "results",
    "trim_cache",
]

#: the directory holding the airlean package: the source checkout, or site-packages
REPO = Path(__file__).resolve().parent.parent
#: running from a source checkout (editable install), which has tests/, scripts/, docs/, ...
CHECKOUT = (REPO / "pyproject.toml").exists() and (REPO / "airlean").is_dir()


def require_checkout(command: str) -> None:
    """Fail with a clear UsageError when a developer-only command runs outside a source checkout."""
    if not CHECKOUT:
        from .errors import UsageError
        raise UsageError(
            f"`{command}` requires an AIRLean git source checkout (not an installed wheel)"
        )


def _default_out() -> Path:
    env = os.environ.get("AIRLEAN_OUT")
    if env:
        return Path(env).expanduser().resolve()
    return REPO / "out" if CHECKOUT else Path.home() / ".cache" / "airlean"


OUT = _default_out()
RECORDINGS = OUT / "recordings"
CACHE = OUT / "cache"
RESULTS = OUT / "results"


def _main_checkout(repo: Path) -> Path:
    """The main checkout when `repo` is a git worktree, else `repo`. A worktree's .git is a file
    naming <main>/.git/worktrees/<name>, whose `commondir` leads back to <main>/.git. The main
    checkout holds the .venv and out/venvs that worktrees share."""
    try:
        gitdir = repo / (repo / ".git").read_text().split("gitdir:", 1)[1].strip()
        return (gitdir / (gitdir / "commondir").read_text().strip()).resolve().parent
    except (OSError, IndexError):       # .git is a folder (or missing): not a worktree
        return repo


#: the checkout holding .venv: REPO, or the main checkout when REPO is a git worktree
MAIN = _main_checkout(REPO) if CHECKOUT else REPO


def _default_venvs() -> Path:
    env = os.environ.get("AIRLEAN_VENVS")
    if env:
        return Path(env).expanduser()
    if CHECKOUT and not os.environ.get("AIRLEAN_OUT"):
        return MAIN / "out" / "venvs"
    return OUT / "venvs"


VENVS = _default_venvs()


def corpus(*parts: str) -> Path:
    """Library sources fetched for `suite` and `setup --mlx-air`: $AIRLEAN_CORPUS, else corpus/
    of the checkout, else <OUT>/corpus for an installed package."""
    env = os.environ.get("AIRLEAN_CORPUS")
    root = Path(env).expanduser() if env else REPO / "corpus" if CHECKOUT else OUT / "corpus"
    return root.joinpath(*parts)


def ggml_src() -> Path:
    """llama.cpp checkout with a Metal build in build/ (see airlean/targets/ggml.py for the
    build commands): $AIRLEAN_GGML_SRC, default <OUT>/build/llama.cpp-b13115."""
    env = os.environ.get("AIRLEAN_GGML_SRC")
    return Path(env).expanduser() if env else OUT / "build" / "llama.cpp-b13115"


#: recorder dylibs, libmtlrec-<hash>.dylib (built from airlean/record/interpose.m)
RECORDER_DIR = CACHE / "record"
#: GPU runner: .ll -> .metallib cache and request/response scratch files
GPU_CACHE = CACHE / "gpu"
GPU_TMP = CACHE / "gpu" / "tmp"


def recordings(*parts: str) -> Path:
    return RECORDINGS.joinpath(*parts)


def results(*parts: str) -> Path:
    return RESULTS.joinpath(*parts)


def cache(*parts: str) -> Path:
    return CACHE.joinpath(*parts)


def mlx_air_root(version: str) -> Path:
    """Build directory for an MLX version (ll/, log/, sources.txt, status.txt)."""
    return CACHE / "air" / f"mlx-{version}"


def mlx_air_dir(version: str) -> Path:
    """AIR (.ll) directory for an MLX version ('0.32.4', 'head', ...).

    Returns out/cache/air/mlx-<version>/ll, or the legacy out/air/mlx-<version>/ll if only
    that one exists."""
    new = mlx_air_root(version) / "ll"
    legacy = OUT / "air" / f"mlx-{version}" / "ll"
    if not new.is_dir() and legacy.is_dir():
        return legacy
    return new


def find_recording(category: str, *parts: str) -> Path:
    """out/recordings/<category>/<parts...>, or the legacy out/<category>/<parts...> if only
    that exists (recordings made before the out/ layout was introduced)."""
    new = RECORDINGS.joinpath(category, *parts)
    legacy = OUT.joinpath(category, *parts)
    if not new.exists() and legacy.exists():
        return legacy
    return new


# --------------------------------------------------------------------------- cache size cap

CACHE_MAX_ENV = "AIRLEAN_CACHE_MAX_GB"
CACHE_MAX_GB = 5.0
#: the caches trim_cache may empty, each rebuilt on demand; not air/ (`airlean setup
#: --mlx-air` builds it), record/ (the recorder) or coverage/
EVICTABLE = ("compile", "jit", "metallib_ll", "air_index", "gpu", "results",
             "linked", "dylib", "kernel_metallib", "prove_lrat")
TRIM_EVERY = 86400      # seconds between two trims (stamp file out/cache/.trimmed)
MIN_AGE = 3600          # a file used more recently than this stays: another run may need it


def cache_cap() -> float:
    """The cap in bytes: $AIRLEAN_CACHE_MAX_GB (default 5), 0 for none."""
    v = os.environ.get(CACHE_MAX_ENV) or CACHE_MAX_GB
    try:
        return max(0.0, float(v)) * 2 ** 30
    except ValueError:
        raise ValueError(f"{CACHE_MAX_ENV}={v!r} is not a number of GiB") from None


def trim_cache(cap: float | None = None, *, force: bool = False) -> int:
    """Keep the EVICTABLE caches under out/cache below `cap` bytes (cache_cap()), deleting the
    least recently used files first (last use: the later of access and modification time).
    Runs at most once per TRIM_EVERY unless `force`, so a command pays one stat otherwise.
    Returns the bytes deleted."""
    cap = cache_cap() if cap is None else cap
    stamp = CACHE / ".trimmed"
    now = time.time()
    if cap <= 0 or not CACHE.is_dir():
        return 0
    try:
        if not force and now - stamp.stat().st_mtime < TRIM_EVERY:
            return 0
    except OSError:
        pass
    files = []
    for name in EVICTABLE:
        for d, _, names in os.walk(CACHE / name):
            for n in names:
                try:
                    st = os.lstat(os.path.join(d, n))
                except OSError:
                    continue
                files.append((max(st.st_atime, st.st_mtime), st.st_size, os.path.join(d, n)))
    over = sum(f[1] for f in files) - cap
    freed = 0
    for used, size, path in sorted(files):
        if freed >= over or now - used < MIN_AGE:
            break
        try:
            os.unlink(path)
            freed += size
        except OSError:
            pass
    stamp.touch()
    return freed
