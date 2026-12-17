"""Per-launch result cache (docs/usage.md#result-cache).

A launch's results of stage A (GPU validation replay) and of stages B and C (interpreter,
symbolic stage) are stored under a key made of everything they depend on:

* the launch as recorded, without what only names it in this run (pid, process image, seq,
  command buffer, the pid in its origin) and with its MTLBuffer ids renumbered in order of
  first use; buffer offsets, lengths, GPU addresses and every input byte stay in the key;
* the content of its code: the recorded source and compile options, or the bytes of the
  library file;
* AIRLean itself (the content of its package files), the host (macOS build, chip, Metal
  compiler), Python and the packages that compute results (numpy, PyObjC, llvmlite), and
  the options and AIRLEAN_* variables of the run.

A launch gets no key, and is analysed as usual, when any of its input bytes is unknown at
recording time (stage A would chain them from earlier launches) or its code cannot be read.
Entries live in out/cache/results/ and are trimmed with the other caches (paths.trim_cache).
"""
from __future__ import annotations

import functools
import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path
from typing import Optional

from . import paths
from .dispatch import Dispatch, Finding

ROOT = paths.cache("results")
NOT_KEYED = {"AIRLEAN_OUT", "AIRLEAN_CACHE_MAX_GB", "AIRLEAN_SEAL_LOG", "AIRLEAN_CONTENT_STORE"}     # variables that do not change a result


@functools.lru_cache(maxsize=None)
def tool_id() -> str:
    """Hash of the content of every file of the airlean package (a changed checkout, dirty or
    not, is another tool)."""
    from .leanexe import files_hash
    pkg = Path(__file__).resolve().parent
    return files_hash(pkg, [p for p in sorted(pkg.rglob("*")) if p.is_file() and "__pycache__" not in p.parts
                            and p.suffix in (".py", ".m", ".h", ".metal", ".json", ".toml")])


def _out(argv) -> str:
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


#: packages whose code computes results: the interpreter's numpy (the symbolic stage's too),
#: stage A's PyObjC, the in-process bitcode reader
PACKAGES = ("numpy", "pyobjc-framework-Metal", "llvmlite")


def _package(name: str) -> str:
    from importlib.metadata import PackageNotFoundError, version
    try:
        return f"{name} {version(name)}"
    except PackageNotFoundError:
        return f"{name} -"


@functools.lru_cache(maxsize=None)
def host_id() -> str:
    """The macOS build (its kernel version string), the chip, the Metal compiler, Python and
    the PACKAGES' versions."""
    return "\n".join((platform.mac_ver()[0], os.uname().version,
                      _out(["sysctl", "-n", "machdep.cpu.brand_string"]),
                      _out(["xcrun", "metal", "--version"]).split("\n")[0],    # not its mount path
                      platform.python_version(), *map(_package, PACKAGES)))


@functools.lru_cache(maxsize=4096)
def _file_hash(path: str, size: int, mtime: int) -> str:
    with open(path, "rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()[:32]


@functools.lru_cache(maxsize=4096)
def _text_hash(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:32]


def code_hash(d: Dispatch) -> Optional[str]:
    """Hash of the content of the code launch `d` runs: its recorded source with the compile
    options, else its library file; None when neither can be read, and for a pipeline with
    linked functions (their libraries are code too: such launches are never cached)."""
    if (d.extra or {}).get("linked_functions"):
        return None
    if d.source:
        return _text_hash(d.source + "\0" + json.dumps(d.compile_options or {}, sort_keys=True, default=str))
    import stat as _stat
    from . import sandbox as _sandbox
    lp = d.library_path or ""
    if not lp:
        return None
    try:
        if _sandbox.untrusted():
            lp = str(_sandbox.library(lp))
        st = os.stat(lp)
        if not _stat.S_ISREG(st.st_mode):
            return None
        return _file_hash(lp, st.st_size, st.st_mtime_ns)
    except (OSError, ValueError):
        return None


def _exact(b) -> bool:
    return b.exact() and len(b.data) == b.length


def context(opts: dict) -> str:
    """The part of every key that is the same for all launches of a run: AIRLean, its Lean
    sources (Lean's deciders set the tiers a stored report holds), the host, `opts` (the options
    that change a result) and the AIRLEAN_* variables."""
    from . import leanexe
    env = sorted((k, v) for k, v in os.environ.items() if k.startswith("AIRLEAN_") and k not in NOT_KEYED)
    return json.dumps([tool_id(), leanexe.sources_hash(), host_id(), sorted(opts.items()), env],
                      default=str)


def launch_key(d: Dispatch, ctx: str) -> Optional[str]:
    """The key of launch `d` in a run with context `ctx` (context()), or None when one of its
    inputs is unknown (no snapshot, a snapshot that earlier launches of its command buffer
    make stale, a window of a larger binding) or its code cannot be read."""
    code = code_hash(d)
    reached = d.pointer_targets()
    if code is None or d.extra.get("skipped") or not all(_exact(b) for b in (*d.buffers, *reached)):
        return None
    ids: dict = {}

    def nid(x):
        return ids.setdefault(x, len(ids)) if x else x

    def data(b):
        return None if b is None else hashlib.sha256(b).hexdigest()

    def binding(b):
        return [b.index, b.length, b.offset, nid(b.buffer_id), b.alloc_length, b.data_valid,
                b.logical_length, b.gpu_address, b.extent, b.extent_src, data(b.data),
                data(b.data_before), json.dumps(b.extra, sort_keys=True, default=str)]

    origin = " ".join(w for w in (d.origin or "").split() if not w.startswith("rec:pid="))
    launch = [d.kernel, d.library_kind, d.library_path, code, d.function_constants, d.dispatch_kind,
              list(d.grid), list(d.threads_per_threadgroup), sorted(d.threadgroup_memory.items()),
              [binding(b) for b in sorted(d.buffers, key=lambda b: b.index)],
              sorted((b.index, data(b.data)) for b in d.bytes_args),
              [binding(r) for r in d.resources or ()],
              [dict(f, target=nid(f.get("target")),
                    **({"buffer": nid(f["buffer"])} if f.get("in") == "resource" else {}))
               for f in d.pointer_fixups or ()],
              origin, json.dumps(d.extra, sort_keys=True, default=str)]
    return hashlib.sha256((ctx + json.dumps(launch, sort_keys=True, default=str)).encode()).hexdigest()


def _path(key: str) -> Path:
    return ROOT / key[:2] / f"{key}.json"


def get(key: Optional[str]) -> dict:
    """The entry stored under `key`: {"a": stage A, "b": stages B and C}, each part when stored;
    {} for none (or a damaged entry)."""
    if not key:
        return {}
    try:
        e = json.loads(_path(key).read_text())
        os.utime(_path(key))        # a used entry is the last to be trimmed
        return e if isinstance(e, dict) else {}
    except (OSError, ValueError):
        return {}


def put(key: Optional[str], part: str, value: dict) -> None:
    """Store `value` as part `part` ("a" or "b") of the entry under `key`."""
    if not key:
        return
    p = _path(key)
    e = get(key)
    e[part] = value
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(f"{p.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(e))
    os.replace(tmp, p)


def finding(x: dict, d: Dispatch) -> Finding:
    """A stored finding, back as a finding about launch `d` of this run."""
    f = Finding(**x)
    for k in ("thread", "other_thread"):
        v = getattr(f, k)
        if v is not None:
            setattr(f, k, tuple(tuple(t) if isinstance(t, list) else t for t in v))
    if f.dispatch_origin:
        f.dispatch_origin = d.origin
    return f
