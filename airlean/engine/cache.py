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
import threading
from pathlib import Path

from airlean import paths
from airlean.dispatch import DiskBytes, Dispatch, Finding, LazyBytes, stored

ROOT = paths.cache("results")
NOT_KEYED = {"AIRLEAN_OUT", "AIRLEAN_CACHE_MAX_GB", "AIRLEAN_SEAL_LOG", "AIRLEAN_CONTENT_STORE"}     # variables that do not change a result


@functools.cache
def tool_id() -> str:
    """Hash of the content of every file of the airlean package (a changed checkout, dirty or
    not, is another tool)."""
    from airlean.lean.exe import files_hash
    pkg = Path(__file__).resolve().parents[1]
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


@functools.cache
def host_id() -> str:
    """The macOS build (its kernel version string), the chip, the Metal compiler, Python and
    the PACKAGES' versions."""
    return "\n".join((platform.mac_ver()[0], os.uname().version,
                      _out(["sysctl", "-n", "machdep.cpu.brand_string"]),
                      _out(["xcrun", "metal", "--version"]).split("\n")[0],    # not its mount path
                      platform.python_version(), *map(_package, PACKAGES)))


@functools.lru_cache(maxsize=4096)
def _file_hash(path: str, size: int, mtime: int, ino: int) -> str:
    with open(path, "rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()[:32]


@functools.lru_cache(maxsize=4096)
def _text_hash(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:32]


def _regular_file_hash(lp: str) -> str | None:
    import stat as _stat

    from airlean.engine import sandbox as _sandbox
    if not lp:
        return None
    try:
        if _sandbox.untrusted():
            lp = str(_sandbox.library(lp))
        st = os.stat(lp)
        if not _stat.S_ISREG(st.st_mode):
            return None
        return _file_hash(lp, st.st_size, st.st_mtime_ns, st.st_ino)
    except (OSError, ValueError):
        return None


def _hash_compile_options(opts: dict | None) -> dict | None:
    """Normalize compile_options for hashing: replace nested `libraries` with their content hashes."""
    if not opts:
        return {}
    out = dict(opts)
    libs = out.get("libraries")
    if libs:
        hashed = []
        for lib in libs:
            h = _hash_lib_entry(lib)
            if h is None:
                return None
            hashed.append(h)
        out["libraries"] = hashed
    return out


def _hash_lib_entry(entry: dict) -> dict | None:
    """Content hash of a recorded dynamic-library or linked-function entry; None if unreadable."""
    if not isinstance(entry, dict):
        return None
    if entry.get("unknown") or entry.get("library_origin") == "dag" or "dag_functions" in entry:
        return None
    out: dict = {}
    for k in ("name", "function", "install_name", "library_origin", "function_constants"):
        if k in entry and entry[k] is not None:
            out[k] = entry[k]
    if entry.get("stitched") is not None:
        stitched = entry["stitched"]
        if not isinstance(stitched, dict):
            return None
        s_copy = dict(stitched)
        fns = stitched.get("functions")
        if fns is not None:
            if not isinstance(fns, list):
                return None
            hfns = []
            for f in fns:
                hf = _hash_lib_entry(f)
                if hf is None:
                    return None
                hfns.append(hf)
            s_copy["functions"] = hfns
        out["stitched"] = s_copy
        return out
    if entry.get("source"):
        opts = _hash_compile_options(entry.get("compile_options"))
        if opts is None:
            return None
        out["code"] = _text_hash(entry["source"] + "\0" + json.dumps(opts, sort_keys=True, default=str))
        return out
    lp = entry.get("library_path")
    if isinstance(lp, str) and lp:
        fh = _regular_file_hash(lp)
        if fh is None:
            return None
        out["file"] = fh
        return out
    return None


def code_hash(d: Dispatch) -> str | None:
    """Hash of the content of the code launch `d` runs: its recorded source with compile options
    (hashing nested dynamic libraries by content), else its library file, plus any preloaded
    dynamic libraries and linked functions; None when any required code artifact cannot be read."""
    ex = d.extra or {}
    preloaded = ex.get("preloaded_libraries") or []
    linked = ex.get("linked_functions") or []
    linked_groups = ex.get("linked_groups")
    has_dylibs = bool((d.compile_options or {}).get("libraries") or preloaded)
    has_linked = bool(linked)

    if d.source:
        opts = _hash_compile_options(d.compile_options) if has_dylibs else (d.compile_options or {})
        if opts is None:
            return None
        base = _text_hash(d.source + "\0" + json.dumps(opts, sort_keys=True, default=str))
    else:
        base = _regular_file_hash(d.library_path or "")
        if base is None:
            return None

    if not preloaded and not has_linked:
        return base

    extra_parts: dict = {"base": base}
    if preloaded:
        hp = []
        for lib in preloaded:
            h = _hash_lib_entry(lib)
            if h is None:
                return None
            hp.append(h)
        extra_parts["preloaded"] = hp
    if has_linked:
        hl = []
        for fn in linked:
            h = _hash_lib_entry(fn)
            if h is None:
                return None
            hl.append(h)
        extra_parts["linked"] = hl
        if linked_groups is not None:
            extra_parts["linked_groups"] = linked_groups
    return _text_hash(json.dumps(extra_parts, sort_keys=True, default=str))


def _exact(b) -> bool:
    v = stored(b, "data")
    return b.exact() and v is not None and len(v) == b.length


def context(opts: dict) -> str:
    """The part of every key that is the same for all launches of a run: AIRLean, its Lean
    sources (Lean's deciders set the tiers a stored report holds), the host, `opts` (the options
    that change a result) and the AIRLEAN_* variables."""
    from airlean.lean import exe as leanexe
    env = sorted((k, v) for k, v in os.environ.items() if k.startswith("AIRLEAN_") and k not in NOT_KEYED)
    return json.dumps([tool_id(), leanexe.sources_hash(), host_id(), sorted(opts.items()), env],
                      default=str)


def context_a(*, repeats: int) -> str:
    """Stage A cache context: depends only on options that affect GPU replay."""
    return context({"stage": "a", "repeats": repeats})


def context_b(*, sem_time_limit: float | None, symb: bool, threadgroups: str | None) -> str:
    """Stage B/C cache context: depends only on options that affect semantic/symbolic analysis."""
    return context({"stage": "b", "sem_time_limit": sem_time_limit, "symb": symb,
                    "threadgroups": threadgroups})


def _data_hash(v) -> str | None:
    if v is None:
        return None
    src = getattr(v, "src", None)
    if isinstance(src, tuple) and len(src) >= 3 and src[0] == "pack":
        return f"pack:{src[2].hex()}:{v.lo}:{v.n}"
    if isinstance(v, DiskBytes) and v.digest is not None:
        return v.digest
    raw = v.get() if isinstance(v, LazyBytes) else v
    return hashlib.sha256(raw).hexdigest()


_EXTRA_NON_SEMANTIC = frozenset({"python", "linked_functions", "linked_groups", "preloaded_libraries"})


def launch_key(d: Dispatch, ctx: str) -> str | None:
    """The key of launch `d` in a run with context `ctx` (context()), or None when one of its
    inputs is unknown (no snapshot, a snapshot that earlier launches of its command buffer
    make stale, a window of a larger binding) or its code cannot be read."""
    code = code_hash(d)
    reached = d.pointer_targets()
    if code is None or d.extra.get("skipped") or not all(_exact(b) for b in (*d.buffers, *reached)):
        return None
    ids: dict = {}
    need_gpu_addr = bool(d.pointer_fixups or d.resources)

    def nid(x):
        return ids.setdefault(x, len(ids)) if x else x

    def binding(b):
        return [b.index, b.length, b.offset, nid(b.buffer_id), b.alloc_length, b.data_valid,
                b.logical_length, b.gpu_address if need_gpu_addr else None, b.extent, b.extent_src,
                _data_hash(stored(b, "data")), _data_hash(stored(b, "data_before")),
                json.dumps(b.extra, sort_keys=True, default=str)]

    origin = " ".join(w for w in (d.origin or "").split() if not w.startswith("rec:pid="))
    extra = {k: v for k, v in (d.extra or {}).items() if k not in _EXTRA_NON_SEMANTIC}
    launch = [d.kernel, d.library_kind, code, d.function_constants, d.dispatch_kind,
              list(d.grid), list(d.threads_per_threadgroup), sorted(d.threadgroup_memory.items()),
              [binding(b) for b in sorted(d.buffers, key=lambda b: b.index)],
              sorted(d.nil_buffers),
              sorted(((b.index, _data_hash(b.data), b.attribute_stride) for b in d.bytes_args),
                     key=lambda t: (t[0], t[1], -1 if t[2] is None else t[2])),
              [binding(r) for r in d.resources or ()],
              [dict(f, target=nid(f.get("target")),
                    **({"buffer": nid(f["buffer"])} if f.get("in") == "resource" else {}))
               for f in d.pointer_fixups or ()],
              origin, json.dumps(extra, sort_keys=True, default=str)]
    return hashlib.sha256((ctx + json.dumps(launch, sort_keys=True, default=str)).encode()).hexdigest()


def _path(key: str) -> Path:
    return ROOT / key[:2] / f"{key}.json"


def get(key: str | None) -> dict:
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


def _acquire_put_lock(lock_path: Path) -> int:
    import fcntl
    while True:
        lock_path.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            st_fd = os.fstat(fd)
            try:
                st_path = os.stat(lock_path)
            except FileNotFoundError:
                os.close(fd)
                continue
            if (st_fd.st_dev, st_fd.st_ino) == (st_path.st_dev, st_path.st_ino):
                return fd
        except BaseException:
            os.close(fd)
            raise
        os.close(fd)


def put(key: str | None, part: str, value: dict) -> None:
    """Store `value` as part `part` ("a" or "b") of the entry under `key`."""
    if not key:
        return
    p = _path(key)
    fd = _acquire_put_lock(p.parent / ".put.lock")
    try:
        e = get(key)
        e[part] = value
        tmp = p.with_name(f"{p.name}.{os.getpid()}.{threading.get_ident()}.tmp")
        try:
            tmp.write_text(json.dumps(e))
            os.replace(tmp, p)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    finally:
        os.close(fd)


def finding(x: dict, d: Dispatch) -> Finding:
    """A stored finding, back as a finding about launch `d` of this run."""
    f = Finding(**x)
    for k in ("thread", "other_thread"):
        v = getattr(f, k)
        if v is not None:
            setattr(f, k, tuple(tuple(t) if isinstance(t, list) else t for t in v))
    if f.dispatch_origin:
        f.dispatch_origin = d.origin
    if f.details is not None:
        py = (d.extra or {}).get("python")
        if py:
            f.details["python"] = py
        else:
            f.details.pop("python", None)
    return f
