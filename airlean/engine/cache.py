"""Per-launch result cache delegating canonical key derivation & eviction planning to Lean `utilcmd`."""
from __future__ import annotations

import functools
import hashlib
import json
import os
import platform
import subprocess
import threading
from collections.abc import Iterable
from pathlib import Path

from airlean import paths
from airlean.dispatch import DiskBytes, Dispatch, Finding, LazyBytes, stored
from airlean.lean import corecmd

ROOT = paths.cache("results")
CACHE_MODE_ENV = "AIRLEAN_CACHE_MODE"
CACHE_MODES = ("none", "update", "replay", "rebuild", "offline", "cleanup")
NOT_KEYED = {"AIRLEAN_OUT", "AIRLEAN_CACHE_MAX_GB", "AIRLEAN_CACHE_MODE", "AIRLEAN_SEAL_LOG", "AIRLEAN_CONTENT_STORE"}
PACKAGES = ("numpy", "pyobjc-framework-Metal", "llvmlite")
_EXTRA_NON_SEMANTIC = frozenset({"python", "linked_functions", "linked_groups", "preloaded_libraries"})
_LIB_META_KEYS = ("name", "function", "install_name", "library_origin", "function_constants")
_ACCESSED_LOCK, _ACCESSED_KEYS = threading.Lock(), set()


class CacheMissError(RuntimeError):
    def __init__(self, key: str | None, *, part: str | None = None):
        self.key, self.part = key, part
        super().__init__(f"offline cache miss for key {key!r}" + (f" (part={part!r})" if part else ""))


def cache_mode(mode: str | None = None) -> str:
    raw = os.environ.get(CACHE_MODE_ENV, "") if mode is None else mode
    resolved = (raw or "").strip().lower() or "update"
    if resolved not in CACHE_MODES:
        raise ValueError(f"invalid {CACHE_MODE_ENV}={raw!r} (expected one of: {', '.join(CACHE_MODES)})")
    return resolved


def _record_accessed(key: str) -> None:
    with _ACCESSED_LOCK:
        _ACCESSED_KEYS.add(key)


def accessed_keys() -> set[str]:
    with _ACCESSED_LOCK:
        return set(_ACCESSED_KEYS)


def reset_accessed_keys() -> None:
    with _ACCESSED_LOCK:
        _ACCESSED_KEYS.clear()


@functools.cache
def tool_id() -> str:
    from airlean.lean.exe import files_hash
    pkg = Path(__file__).resolve().parents[1]
    return files_hash(pkg, [p for p in sorted(pkg.rglob("*")) if p.is_file() and "__pycache__" not in p.parts
                            and p.suffix in (".py", ".m", ".h", ".metal", ".json", ".toml")])


def _out(argv) -> str:
    try:
        return subprocess.run(argv, capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def _package(name: str) -> str:
    from importlib.metadata import PackageNotFoundError, version
    try:
        return f"{name} {version(name)}"
    except PackageNotFoundError:
        return f"{name} -"


@functools.cache
def host_id() -> str:
    return "\n".join((platform.mac_ver()[0], os.uname().version, _out(["sysctl", "-n", "machdep.cpu.brand_string"]),
                      _out(["xcrun", "metal", "--version"]).split("\n")[0],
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
        lp = str(_sandbox.library(lp)) if _sandbox.untrusted() else lp
        st = os.stat(lp)
        return _file_hash(lp, st.st_size, st.st_mtime_ns, st.st_ino) if _stat.S_ISREG(st.st_mode) else None
    except (OSError, ValueError):
        return None


def _hash_list(items: list) -> list | None:
    out = [_hash_lib_entry(x) for x in items]
    return None if any(h is None for h in out) else out


def _hash_src_opts(source: str, opts: dict | None, hash_libs: bool = True) -> str | None:
    o = dict(opts or {})
    if hash_libs and (libs := o.get("libraries")):
        if (hashed := _hash_list(libs)) is None:
            return None
        o["libraries"] = hashed
    return _text_hash(source + "\0" + json.dumps(o, sort_keys=True, default=str))


def _hash_lib_entry(entry: dict) -> dict | None:
    if (not isinstance(entry, dict) or entry.get("unknown")
            or entry.get("library_origin") == "dag" or "dag_functions" in entry):
        return None
    out = {k: entry[k] for k in _LIB_META_KEYS if entry.get(k) is not None}
    if (stitched := entry.get("stitched")) is not None:
        if not isinstance(stitched, dict):
            return None
        s_copy = dict(stitched)
        if (fns := stitched.get("functions")) is not None:
            if not isinstance(fns, list) or (hfns := _hash_list(fns)) is None:
                return None
            s_copy["functions"] = hfns
        return {**out, "stitched": s_copy}
    if entry.get("source"):
        return {**out, "code": c} if (c := _hash_src_opts(entry["source"], entry.get("compile_options"))) else None
    if isinstance(lp := entry.get("library_path"), str) and lp and (fh := _regular_file_hash(lp)) is not None:
        return {**out, "file": fh}
    return None


def code_hash(d: Dispatch) -> str | None:
    ex = d.extra or {}
    preloaded, linked = ex.get("preloaded_libraries") or [], ex.get("linked_functions") or []
    if d.source:
        has_libs = bool((d.compile_options or {}).get("libraries") or preloaded)
        base = _hash_src_opts(d.source, d.compile_options, hash_libs=has_libs)
    else:
        base = _regular_file_hash(d.library_path or "")
    if base is None or (not preloaded and not linked):
        return base
    parts: dict = {"base": base}
    for k, items in (("preloaded", preloaded), ("linked", linked)):
        if items:
            if (h := _hash_list(items)) is None:
                return None
            parts[k] = h
    if linked and (lg := ex.get("linked_groups")) is not None:
        parts["linked_groups"] = lg
    return _text_hash(json.dumps(parts, sort_keys=True, default=str))


def _exact(b) -> bool:
    return b.exact() and (v := stored(b, "data")) is not None and len(v) == b.length


def context(opts: dict) -> str:
    """Canonical per-run cache context derived via Lean `utilcmd cache_key` (filters `NOT_KEYED`)."""
    from airlean.lean import exe as leanexe
    return corecmd.ask(
        "utilcmd", "cache_key", kernel_name="__ctx__", air_sha256="ctx",
        launch_params=[["tool", tool_id()], ["lean", leanexe.sources_hash()],
                       ["host", host_id()], ["opts", json.dumps(sorted(opts.items()), default=str)]],
        flags=[[k, v] for k, v in os.environ.items() if k.startswith("AIRLEAN_")],
    )["cache_key"]


def context_a(*, repeats: int) -> str:
    return context({"stage": "a", "repeats": repeats})


def context_b(*, sem_time_limit: float | None, symb: bool, threadgroups: str | None) -> str:
    return context({"stage": "b", "sem_time_limit": sem_time_limit, "symb": symb, "threadgroups": threadgroups})


def _data_hash(v) -> str | None:
    if v is None:
        return None
    if isinstance(src := getattr(v, "src", None), tuple) and len(src) >= 3 and src[0] == "pack":
        return f"pack:{src[2].hex()}:{v.lo}:{v.n}"
    if isinstance(v, DiskBytes) and v.digest is not None:
        return v.digest
    return hashlib.sha256(v.get() if isinstance(v, LazyBytes) else v).hexdigest()


def launch_key(d: Dispatch, ctx: str) -> str | None:
    """Canonical SHA-256 key of launch `d` in context `ctx` via Lean `utilcmd cache_key`, or None."""
    if ((code := code_hash(d)) is None or d.extra.get("skipped")
            or not all(_exact(b) for b in (*d.buffers, *d.pointer_targets()))):
        return None
    ids, need_gpu_addr = {}, bool(d.pointer_fixups or d.resources)
    nid = lambda x: ids.setdefault(x, len(ids)) if x else x

    def binding(b):
        return [b.index, b.length, b.offset, nid(b.buffer_id), b.alloc_length, b.data_valid, b.logical_length,
                b.gpu_address if need_gpu_addr else None, b.extent, b.extent_src,
                _data_hash(stored(b, "data")), _data_hash(stored(b, "data_before")),
                json.dumps(b.extra, sort_keys=True, default=str)]

    extra = {k: v for k, v in (d.extra or {}).items() if k not in _EXTRA_NON_SEMANTIC}
    launch = [
        d.library_kind, d.function_constants, d.dispatch_kind, list(d.grid), list(d.threads_per_threadgroup),
        sorted(d.threadgroup_memory.items()), [binding(b) for b in sorted(d.buffers, key=lambda b: b.index)],
        sorted(d.nil_buffers),
        sorted(((b.index, _data_hash(b.data), b.attribute_stride) for b in d.bytes_args),
               key=lambda t: (t[0], t[1], -1 if t[2] is None else t[2])),
        [binding(r) for r in d.resources or ()],
        [dict(f, target=nid(f.get("target")), **({"buffer": nid(f["buffer"])} if f.get("in") == "resource" else {}))
         for f in d.pointer_fixups or ()],
        " ".join(w for w in (d.origin or "").split() if not w.startswith("rec:pid=")),
        json.dumps(extra, sort_keys=True, default=str),
    ]
    return corecmd.ask(
        "utilcmd", "cache_key", kernel_name=d.kernel or "", air_sha256=code,
        launch_params=[["ctx", ctx], ["launch", json.dumps(launch, sort_keys=True, default=str)]],
    )["cache_key"]


def _path(key: str) -> Path:
    return ROOT / key[:2] / f"{key}.json"


def _read_raw(key: str) -> dict:
    try:
        p = _path(key)
        e = json.loads(p.read_text())
        os.utime(p)
        return e if isinstance(e, dict) else {}
    except (OSError, ValueError):
        return {}


def lookup(key: str | None, *, mode: str | None = None, part: str | None = None) -> dict:
    m = cache_mode(mode)
    if not key or m in ("none", "rebuild"):
        return {"hit": False, "entry": {}, "key": key, "mode": m, "reason": "unkeyable" if not key else f"mode:{m}"}
    e = _read_raw(key)
    if m == "cleanup":
        _record_accessed(key)
    hit = bool(e) and (part is None or part in e)
    return {"hit": hit, "entry": e if hit else {}, "key": key, "mode": m, "reason": None if hit else "miss"}


def get(key: str | None, *, mode: str | None = None, part: str | None = None) -> dict:
    res = lookup(key, mode=mode, part=part)
    if res["mode"] == "offline" and res["reason"] == "miss":
        raise CacheMissError(key, part=part)
    return res["entry"]


def _acquire_put_lock(lock_path: Path) -> int:
    import fcntl
    while True:
        lock_path.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o600)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            st_fd, st_p = os.fstat(fd), os.stat(lock_path)
            if (st_fd.st_dev, st_fd.st_ino) == (st_p.st_dev, st_p.st_ino):
                return fd
        except FileNotFoundError:
            pass
        except BaseException:
            os.close(fd)
            raise
        os.close(fd)


def put(key: str | None, part: str, value: dict, *, mode: str | None = None) -> None:
    if not key or (m := cache_mode(mode)) in ("none", "replay", "offline"):
        return
    p = _path(key)
    fd = _acquire_put_lock(p.parent / ".put.lock")
    try:
        e = {**({} if m == "rebuild" else _read_raw(key)), part: value}
        tmp = p.with_name(f"{p.name}.{os.getpid()}.{threading.get_ident()}.tmp")
        try:
            tmp.write_text(json.dumps(e))
            os.replace(tmp, p)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
        if m == "cleanup":
            _record_accessed(key)
    finally:
        os.close(fd)


def _stat_entry(p: Path) -> tuple[int, int]:
    try:
        st = p.stat()
        return int(st.st_size), int(st.st_atime)
    except OSError:
        return 0, 0


def cleanup_cache(used_keys: Iterable[str] | None = None, *, root: Path | None = None, dry_run: bool = False) -> dict:
    """Mark-and-sweep GC delegated to Lean `utilcmd cache_evict_plan`."""
    keep, base = accessed_keys() if used_keys is None else set(used_keys), ROOT if root is None else Path(root)
    files, entries = {}, []
    for p in (sorted(base.rglob("*.json")) if base.is_dir() else ()):
        if p.is_file():
            sz, atime = _stat_entry(p)
            files[p.stem] = (p, sz)
            entries.append({"key": p.stem, "size_bytes": sz, "last_access_sec": atime, "pinned": p.stem in keep})
    plan = (corecmd.ask("utilcmd", "cache_evict_plan", max_bytes=0, entries=entries)
            if entries else {"evict_keys": [], "keep_keys": []})
    removed_keys, freed_bytes = [], 0
    for k in plan["evict_keys"]:
        p, sz = files[k]
        if not dry_run:
            try:
                p.unlink()
            except OSError:
                continue
        removed_keys.append(k)
        freed_bytes += sz
    return {"kept": len(plan["keep_keys"]), "removed": len(removed_keys),
            "freed_bytes": freed_bytes, "removed_keys": removed_keys, "dry_run": dry_run}


def promote_cached_result(entry: dict, *, timeout_s: float | None = None, step_limit: int | None = None) -> dict | None:
    if not isinstance(entry, dict) or not entry:
        return None
    if not entry.get("budget_hit", False):
        es, st = entry.get("elapsed_s"), entry.get("steps")
        if (timeout_s is not None and (es is None or float(es) > float(timeout_s))) or (
            step_limit is not None and (st is None or int(st) > int(step_limit))
        ):
            return None
        return dict(entry)
    ct, cs = entry.get("timeout_s", entry.get("cached_timeout")), entry.get("step_limit", entry.get("cached_steps"))
    if ((ct is None and cs is None)
            or (ct is not None and (timeout_s is None or float(timeout_s) > float(ct)))
            or (cs is not None and (step_limit is None or int(step_limit) > int(cs)))):
        return None
    return dict(entry)


def finding(x: dict, d: Dispatch) -> Finding:
    f = Finding(**x)
    for k in ("thread", "other_thread"):
        if (v := getattr(f, k)) is not None:
            setattr(f, k, tuple(tuple(t) if isinstance(t, list) else t for t in v))
    if f.dispatch_origin:
        f.dispatch_origin = d.origin
    if f.details is not None:
        if py := (d.extra or {}).get("python"):
            f.details["python"] = py
        else:
            f.details.pop("python", None)
    return f
